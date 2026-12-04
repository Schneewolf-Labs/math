import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c0M : Machine 4 := unpackMachine4 1537447257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf03c0c00c300f0c00c200f080031000c0000c003c40303
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1537447277
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0000c0f0300f0c0002000c0000c003c403c2
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1537463437
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00f0c000f03c0c03c200c0c00c30033400f100034003c000c03030000c400c2
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1537479437
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0f0300f0c000f003c400cd000c03030000f003c2
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1537495437
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3cf3f3c03f3c3cffc003c30f033c
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf3340f10ff0ffcfff03f1
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3ff343c20c0c3c3
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1537503437
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3c37f0d0334c0df0343f10cc40f1003430d
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c3003c30f0f083033f37fcd03080c3
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1537511437
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c030303c0c03c300f0800cd00c08003c000c03030003c40c03
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1537519437
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf03c0c00c300f0c00cd00f08003c000c03030003c40303
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1537575437
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf030c3c3003fcfd0f080fd03c43f133f4303
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1537583437
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30c0c0c3003cffdfff7cfd03f4cfd0ff43c2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1537591437
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f080f0300f0c00f1000c03030000f000fd
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1537599437
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f080f0300f0c00f1000c03030000f000fd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1540647457
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003380f0300f0c00f1000c0003c0c0c403c2
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1547047457
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00cf00338000303c0c000200f083031000c0003c003c4000e
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1550247457
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0f0300f0c000f003c403c2000c0003c0c0c400ce
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1556647457
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x839659ce6c60e5ce739b1839600166c60e580002810000000ca060e580b39b1441c59b17900884e6ccb8441c02b179008800accb800000000601107000058c022059b32e11074e6c5e4
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2213665d5c004333585b0010019606c00066b64030220000dc5c0881599757441d39cd8b910700b362e441c59cd8b80003335b2200113666b040000065302441c00158b80000ca6403
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1096391361) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4d992b32ccd67399673016739b0b3600ac00ca00140018000), (unpackWindows 4 3 5 0x22088380040000), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1096391361) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1563047457
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c030303c0c03c300338030200f083031000c0003c003c40c03
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1566247457
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf03c0c00c300f0c03c2003383031000c0003c003c40303
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1572647457
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c430313c0c4f03c000c0003c0c0f3f03c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f0300f0cf0fe00f0800fe0c3fbf0fe
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1579047457
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03efc00bf0f13c00803c20c3c43031003c7c030000c0c030000f0f0f1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03c00cf0c03c0f0300f0cf00f3cff803fe0cff8f0fe003f830fefc3fbf3fe
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1582247457
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0800f10c3c730f1300f03031000c0c030000f33031
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f300f0033c30cf03c0c03c3303f803fe30ff8300f
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1595047457
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003f80f0300f0c00f1000c0003c0c0c403c2
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1598247457
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003f80f0300f0c00f1000c0003c0c0c403c2
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1537447477
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf03c0c03c30003c3002000c0003c003c403c2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1537447497
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000cc3c20000f0003c03c403c2000c0003c003c703c2
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cfc0f0cc3c30033c3f0303c0f0f0333c0c03c3
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2817455217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcf03c0c03c3000340030003c403c2
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2817471217
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0000c0f0300f0c0002000c000f10003403c2
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 2817535277
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f08c3c2c03f4c00200f0b00f1000f4300c000c03030003c400fd
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cf00f0f03c330f0f0f0333c0c3003c000cc00303c0c3f03
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2817535477
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c03c030f03c0c30c200f0803c3003f400f1000f4303c000c03030300c4f002
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 2836743217
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x113766b0510600ae5e5831739ce6e60c580b39b9831659ce6e400415d9ac1441800016360c580002810000000ca04088166ecb00000000060008800aecb0022139bb2c20c580059b9
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x221376595c0043b3585b0010019606c00066b64030220000d85c08815d9657441939cdcb910600b372e441859cdcb80003b35b22441939b9794000006530244180015cb80000ca6403
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169865237989) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4dd92bb2ecd67399673016739b8b3700ae00ca00140018000), (unpackWindows 4 3 5 0x22088300040000), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169865237989) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 2817551217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033c00c300c0c0f0300f0c30020030800f1000c00031000f403c2
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 4100647217
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcf03c0c03c300f080030003c4000e
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 4103847217
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c030303c0c03c30003800c200f0800f1000c00031000080003
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 4132663217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30800cd0000800f1000c03030000c4000d
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03c30003c0f03000f8000300c0c00c3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 4132671217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000f80f0300f0c00cd000c03030003c403c2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 4132679217
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf0000c0f0300f0c000200f0800f1000c0303000334003e
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 4132695217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x441837be4b51063def92d4418000e4b60c5bdef7c80000000ca05106006f92d831601bdf200883df2cb08316000df200880072cb0000000006020c58000180022037cb2c20c58def7c8
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x220f96595c0044b3585b0010019606c00066b64030220000d85c0880e596574418f7c979910600725e6441837c9799106000058e0010f966b04000006530200012cd6c880000ca6403
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088789185) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7cb2396659abdf21be401c9ef78def00de01940018000), (unpackWindows 4 3 5 0x22088300040000), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088789185) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 4132703217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4210000100e4840000403449c00016380040e9bb4ac49c000e1480890074db9e4980000c080000003281000000006024e58000180449c000e8b40000065302
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x303a6e56c189007476f9724001b8cc1890070e3bc4b8000e50f92e000091b0010019646e5c9000060f9724000100c0000ca64030224000dc5c0005376c23
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3926673851395) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe9b00e801940018000), (unpackWindows 12 3 5 0xe4b9897000c4b92062404491277248921084200040000), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3926673851395) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 4132711217
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03c30003c0f030300c03030030c003e00c0803c20033400300c0c000f1000080003
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 4132719217
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c030303c0c03c3000f8000200f0800f1000c03030003340003
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 4132751217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400fd0c3f7f030000c030303c0c000f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f0300f0cf03e00f08003e0c0fbf03e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 4132759217
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf8000300f0b03c230f0800fdc03f400f1000c03030c03c4c002
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfc0f0cc3c30c03ccf030fc0c0f033000c3003c3c0c03c3
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 4132791217
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000f80f0300f0c00fd000c03030003c403c2
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 4132799217
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000f80f0300f0c00fd000c03030003c403c2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14340647237
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff00f0803ce03c0c00cc003c4000c000c0c0300c03030f1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14347047237
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00ff0000c00ce00f380f0300f0830f100008300c000c0c030003c4000e
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14350247237
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c3003c430f1000c0c0300c03003c2
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14356647237
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc56e8510780036a983d401b67820f5366d9e00000000ca040044db8ac0441e36e1551107800050c000000006020f50000180001036e2b01107cdb8554
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x462b781b0220dc55f7c00056e64030220000de5c004006581b022001b70f8088366dc3e441f36cdaa4000006530200018adcc080000ca6403
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170258736809) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136e06dc62b76e2b36cc6d9b66d00da01940018000), (unpackWindows 4 3 5 0x220883c0040000), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170258736809) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14363047237
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff00f380c0303c0c30f103c08300c000c0c030003c403c2
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14366247237
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c3003c430f1000c0c0300c03003c2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14382247237
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f10c030f00c000c0c030f00c3f00c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc00ff0c3fcf0fffcff80f0300ff833fe3cff803c3
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14337455257
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc30300cc3330ff000c0c3033c000c
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc0340cdc3370f100c703103c400d
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033f08303cc0c3c2030b0c2330b3c2
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03fc03fc30c3c3cf0c33f
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 14337495257
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f103c70f1c0c4ccc3f333313030cf03fc033000c0c303cc0f0c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cfc0ff0f0c303030c03f0f0b3cd330b0cdcc340cd0f34fc2
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14337503257
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4167abd1001118eaf440044e3abd1022938c74f40000003281022918c74f408a1671d3d451e02ce3a1147ce318e8451e59c63a114e80059b000000000601147800050c451f18c63a28f50000281
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x111d5e98c0044f57a63022938e9f7c08a00acebf022918e9f7c08a167a7df0228000de5c0000ca64030001abe100c0004f57c2200000194c080004757c22451e00158a80040065a1b
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37044829557) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x167a9c7518ea7abc757016659c6718c63100ca00140018000), (unpackWindows 4 3 5 0x2288a3c0040000), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37044829557) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 14337511257
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c54tll c54tlr
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3c30c0c0c300fcfc233083c20c083cdcf34c023c08003
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14337575257
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc703d3f3303103c4ff03030cf000c0c300fc0ccc
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03f0cfc3c20c0f3fdc3f43fd33080c3
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 14337591257
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0c40f1c0f4c0c3330cf000c0c303fc0fcc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c300fc33f3f08303cff4cc20f080c3
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14337447277
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000f03c230f080003c03c4c002000c0300c003c403c2
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c330f0c00ff33c0c3f030c00c0f03c3c0c03c3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14337447297
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30003c0f08c3c20000f00f1000c0300c003c403c2
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc0f0cc3c3003fc3f0303c0f0f0333c0c03c3
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14337447337
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c00f1000c0000c0c03003c2
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14337471357
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000303c0c03c3000340002000c0300c003c403c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14340647377
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0300c003c4000e
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 14347047377
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000303c0c03c30000803c2000c0300c003c4000e
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14350247377
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0000c0f0300f0c03c2000c0300c003c4000e
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14356647377
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0300c003c4000e
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14363047377
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000303c0c03c30000803c2000c0300c003c4000e
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14366247377
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0000c0f0300f0c03c2000c0300c003c4000e
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14382247377
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c000cc3c2000fb003ec03c403c2000c0300c003c703c2
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c330f0c00ff33c0c3f030c00c0f03c3c0c03c3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14388647377
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc433cc0c3303ccc0ff303c0c0cc300cf0000c000f00c0303f0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03f0c00ff033fc0f3e03c0c0c3e03f08003e00cf803c3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 14391847377
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0300c003c4003e
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14337495437
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033cffc0c3cf0f0f3c
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c70tll c70tlr
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3c30c0c0c300fffcd0f34fcd3337ffc03c40cdf3343c2
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 14337503437
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff00310cc7cfc3cf3f3c33f0ffc
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd3c37f0d3037c0d0c340cd
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c303083c20c0c3c3
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 14337575437
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0c3c00c0c30f0c3c3c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0c30f0c03ff3f43c20fc40fd33f4303
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 14337583437
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc03c7c3c33f3c3000c0c3030f3cfc
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0c30f0c03ffff43c2f3f43fd3ff4303
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 14340647457
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c230f0b00f13c0c400f100f08303c0c0c7003c000c0003c300f33031
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00f0f03c330f0f0f0333c0c30cec0338c0ce03c0c3f03
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 14347047457
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e0c33803c2c0f08c3c2003c700f1000c0303c3c0c70002
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0cc3c3c3c0ccf03c000cc00303c0c3f03
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 14356647457
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x110c96739b183d602ce6c60f596739b100013656e860f580002810000000ca0510c80059b1441e59b1750004166cac0001139b2b0008800accbc00000000601107800058c022139b32f1107ce6c5d4
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10cade06c0884d957df0220000de5c0000ca640300015b9900c004006581b022002cd999107967362e441f39cd8b800032b7302443339ce6c40000065302441e00158b80884e73666
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265006422449) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcade6cace732ce602ce736166c00ca00140018000), (unpackWindows 4 3 5 0x220883c0040000), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265006422449) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 14372647457
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00fffc3f830fe3c3f80f03003c4f031fc0c4f03c000c0303cfc0f003c2
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 14337455477
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc00830cd0c00b00cdc03c400cd30334303cc00f0c03c3c0c000300c0c33030000f000f1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc303f003ff003f30f0c003f300fc03c333c0c3f0303c0c03c2c0f08c3c2c3c0f03c3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 14337463477
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xdc00c400f1c03c4303c000c030303c0c00031
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c2c0308c0c200f08f0020033700cd0c33400c2
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3c0ccf030fc0c330300c0f030330c0c0f03
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc00fc303f003fcc3c33030c03c3c0f0c003f
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 14337479477
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0b03c20c33700cd30334f002c03c4303c003c73030000c030303c0c000cd
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fcc03f000ff003f0c0fc03c3c0f0ccf0303c0f0f030fc0cc3c3
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 14337495477
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28f6ce739c0451a004e7028f682739c0451a09ce70008a027cdbc00000000601147800058ca3da000266008a4e7cdbc
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22939cf8d408a0273e35451f39cf8d40004f97ca1001139f2f41147ce7c5dc0000000ca051478013e35
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187238066624) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x329900e8f5ce73872453739ce1ca8f5827387200000194c0800072f93024536004e1c914d8273872
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22939c1bbc08a4f977e7022809c1bbd14780066af0228000de5c0040065a1b0011cbe686d147ce706af
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99771395) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814679974658) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e7ce5f33e5e7398273002601940018000), (unpackWindows 4 3 5 0x2288a3c0040000), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187238066624) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99771395) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814679974658) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 14337503477
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46a3abd1022809eb4f4004463abd10229a8c74f51478013d35022918c74f408a4f51d3d451e09ea3a1147ea318e8451f3d463a28f6800099800000000601147800058c451f18c63a00000003281
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x111d5e98c0046b57a630229a8e9f7d14780066af022918e9f7c08a4f5a7df0228000de5c0000ca64030001abe100c0004757c22a3d60000c0800000653020001ad5f0880040065a1b
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156950993) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4f5a04f5a8ea31d6b578eae004e7a8ea318c6201940018000), (unpackWindows 4 3 5 0x2288a3c0040000), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156950993) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14337519477
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff00f0c03c203c0c303f00f3400f10c33430f0000c0f0300c0f0f002
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 14337535477
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdfc0f000f10c3f4303c000c0f030fc0c0f03c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0fcf03ffc0fc0f033c00bf00200f0803c3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14337559477
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcf03ffc0fc03c300f080f030c0fff0fd0c3f4f0fd0c0f000303c0c3f030003c4f002
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 14337447497
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000fc3c20000f0003c03c403c2000c0303c003c703c2
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc0f0fc3c3003fcff0303c0f0f03f3c0c03c3
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 14337447537
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff003fc0cff00ffc0c0f000fc000c003f003fc030fc
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f0303fc403c203f0803c3
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14347047577
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3003fc00ce0000c0f030000803c2000c0303c003c4000e
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 14356647577
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc0f03003380cce00f0c00f1033c4303c000c003300ccf003c2
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 1 3 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 14372647577
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0303c003c400fe
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 14388647577
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf083ffc003c40ff10c0f030fc000c003f003fc033fc
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f03003f803fe03ff803c3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 14391847577
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2003c403f103fc433fc000c0303c0c3f03ffc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f03003f803fe03ff803c3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 14395047577
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0303c003c400fe
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 14398247577
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c0303c003c400fe
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 14337447597
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff03c0c03c3003c400300c0f003c2
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15627055217
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00ff0000c00ce00f380f0300f08300d0000800f1000c0c0300c3c4000e
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 15630255217
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c30c3c4300d000c0c030003c403c2
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 15636655217
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x441a37cdea5106cdf37a9441a00014340003f15ba1441a000dea60d5006f9e08354f9be7800040df8ac0000000006020d50000180001137e2b000000003281
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x462b781b0220fc55b7c00056e64030220000da5c004006581b022001bf0d80883e6fc36441b37e1554000006530200018adcc080000ca6403
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169990583637) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137e06fc62b77e2b37cc6f9be6f00de01940018000), (unpackWindows 4 3 5 0x22088340040000), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169990583637) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 15639855217
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x194c080003f15b22441af9ce785106806f9e1441a37ce785106ce739e10010f9e2b0510680037a9001037e2b040000003281000000006020d50000180441a00014340044e78ac1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x43f1585b00113c5616c0883e786d70010019606c0880df86d7022139e1b5c0000ca640300018ad900c0883e73c36022001bf0d80880df3c36022139cf0d80880003697
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82926370) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf0f9e06fc4f157e2b39cdf398df300de01940018000), (unpackWindows 4 3 5 0x22088340040000), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82926370) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15643055217
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff00f380c0303c0c300d03c0800f1000c0c0300c3c403c2
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15646255217
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c30c3c4300d000c0c030003c403c2
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15659055217
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e0c037f00200f0800f1000c0c030fc0c430f1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0cf03ffc0fc03fe0c3f8f0fefc3f80f03
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 15662255217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc037f0f10c034f00d003c430f1000c0c030f00c0f0f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc00ff0c3fcf0fffcff80f0300ff833fe3cff803c3
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15636663217
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f10cc73313cc4031c0c733000c03303cc0c31
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdcc34f0d033700d3034ff10fc73f1003430d
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3ce3f080cec338cc20f080c2cf34fcdc30b3c2
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03f0cff33fc30c3c3cc0cf03030f3c3
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15668663217
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4c3103c70f13fc003100c03f0cfc3031
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd30340cd3fc400dc0370cd
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0fe0ffb3fecf08fc2c308cc20f080fe
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33fccfc0ff0f0f3c33c0c0c3c30c03f
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 15617471217
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000f03c230f0800030c034c002000c000f1c03c403c2
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c330f0c00ff33c0c3f030c00c0f03c3c0c03c3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 15617479217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30003c0f08c3c20000c300d000c000f1c03c403c2
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc0f0cc3c3003fc3f0303c0f0f0333c0c03c3
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 15617495237
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c300d000c0000c003c403c2
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 15617495277
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000303c0c03c30c0340002000c0000c003c403c2
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 15617495297
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0000c0f0300f0c300d000c0000c003c403c2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 15617495337
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c300d000c0000c003c403c2
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 15617495377
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000303c0c03c30c0340002000c0000c003c403c2
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 15617495397
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0000c0f0300f0c300d000c0000c003c403c2
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 15617495437
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c40c3c003c43330000c0303000cc0003c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc03c3003fc03c20cc3400cd033340f03
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 1 3 2 0x0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 15617495497
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c000c03c2c0f08c3c2003c700f1000c0003cc00f0300d
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c330f0c00ff33c0c3f030c00c0f03c3c0c03c3
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 15617495537
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0fc34300d003c403f10f0340c3c00cf00cf0000c000f0000f00f3c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03f0c00ff033fc0fc203c0c3fcd0f33433cd00f0803c3
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15617495557
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c300d000c0003c003c403c2
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 15620711217
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c03c2000c000f10c034000e
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15617535277
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f080003f000803c2c0f0b00f10c0f4f00c000c0f030003c430fd
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0fc3c3c3c0fcf03f000cf00303c0cff03
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15617535297
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c20000c30fd00f0b03c2003c700f1000c0f0303c030303d
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c3f0f0c00fff3c0cff03f000c0f03c3c0c03c3
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 15617535337
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c00ff0c3f403c203c0cf00c003c4000c000c0f0300c030303d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 15617535357
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c203c0c03c3003c4303d000c0f0303c03030fd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 15617535437
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00ff00f08f0fdfc3f40f030c0f7f03c003c7f030000c0f0303c0f030fd
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 15617535497
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000300f0b03c2f0f0b00f10c0f4f03c000c0f030003c430fd
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0fc3c3f3c0cff03fc00c0f03c3c0fff03
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 15617535537
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc003c40ffc0cff0f3fc0fff030fc3c3f00ff0000c0f0303c0f003fc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00f0c0fc3003fc03c203f0833fd0c0f430fd0fff40f03
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 15617535557
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c203c0c03c3003c4303d000c0f0303c0f030fd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
