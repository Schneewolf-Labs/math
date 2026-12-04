import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c0M : Machine 4 := unpackMachine4 3683217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc200380300304302
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 6883217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xe0c080c203040300004002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 77283217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380030c0803003040c2
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 141283217
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c2003800200c00010304302
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 205283217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030800e00080300304302
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 269283217
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380030c0803003040c2
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 397283217
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380030c0803003040c2
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 461283217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c2003800200c00010304302
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 525283217
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030800e00080300304302
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 589283217
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380030c0803003040c2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 717291237
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000300cd
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 717291257
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0020c080c200040c100c0c3000300cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 717291277
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e03040cd00c0c300030002
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 717291297
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000300cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 717291337
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000300cd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 717291357
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0020c080c200040c100c0c3000300cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 717291377
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e03040cd00c0c300030002
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 717291397
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000300cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 717291437
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 717291457
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e30040c100c0c3000f00cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 717291477
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c20038f023008302cc080c2
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 717291497
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc00e00cc0c20c0b3023c0b0c2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 717291557
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 717291577
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 717299217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0020c080c2030400d00c0c3000040cd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 717307217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c200380cd00c0c300304302
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1997315217
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 3277315217
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c302030800e03040cd00c0c300004002
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 4557315217
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c20038033033400200c0c300304302
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 5837315217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 8397315217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 9677315217
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c302030800e03040cd00c0c300004002
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 10957315217
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c20038033033400200c0c300304302
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 12237315217
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 14797315217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0cd00c0c300304302
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 16077315217
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c303004302
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 17357315217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c0c3003040cd
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e00cc0c20c0b3023c0b0c2
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 18637315217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd33340c100c0c30f0c30c1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fc00e3c080c2c308033
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 21197315217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083c103343f000c0c3003c00c1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 22477315217
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0cd00c0c300304302
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 23757315217
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0cd00c0c300304302
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 717331237
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a001f36c3de9800050c832a00014319550000180000000006020c48000180f4d400006019e9800050c
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x303e6ed060ca8003729000c3e6ed059e980037290000000c804d060003e25c418000f897de98003729
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105227210160) c41tll c41tlr
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc418000ebcd9ef00039bbf7bc000e6ecd0600004830001cddb188188007c66e833c000e6ef106006ef56f7bc01bbd38d06006ef56833c01bbd38068000060e000c000e0480007376c1a67bc01bbd3800c0f9b85a
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf83e6c0018000), (unpackWindows 13 3 5 0x7bde67bd067800c4195f7a6cf4c18800d0c41868300030000), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105227210160) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 717331257
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c030330c300070330000c0303000cc0c330
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020033700cd00008ccc1303040cc1c33043cc1
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc20030b00c230308c3020c0080302c0c083302
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0033003cc030e33308000ec003b030e
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 717331277
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304300c0cc330330000c0303000cc0c330
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000b00cd000083cc1033070cc13330400cd
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330b00c230308330200c0b030230c0800c2
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0033003cc030e33308000ec003b030e
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 717331297
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc100337330ccc030330c003043330cccc33030000c0303000cc0300c
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc0cc200038030203334cccd00308030e
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 717331337
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf00cfc00f300fcc030f00f0c00330000c03030030c03330
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3300f0c0fc3030cc0f030030c00030300c03030330c
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc2000380fcd00c0800c2003340ccd0ff3000c10330403cd
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc00f3033cc03f3030cc033300c380f0e000cc0f33
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 717331357
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf00cfc00f300fcc030f00f0c00330000c03030030c03330
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330433cc0ff3000c10fc3030cc0c0303c0c0cc303ccc
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc2000380fcd00c0800c2003340ccd03034030d03c3403cd
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc00f3033cc03f3030cc033300c380f0e000cc0f33
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 717331377
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc03cf00cfc00f30000c0303000cc030f0
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33043fcc003043ccc0cc303f0c0c33033cc
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c47tll c47tlr
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc0cf300fcc0f33000cc0333003cc030e000380c0e0030803cd03f340302033080f0e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 717331437
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc0f3f0fcfc3fcf00f3c0fcf00cfc0f0f003cc030f0fc0c000300c0c0f03000cc3f0f0
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f0f0fcfc3f3ff3c0fcf0ff3c0c3f3f33c0ccf0f33cfc0f3fff00c0f0f03c00cf00f3c
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3403cd0cf34f0cd0033430cdfc33400c13fff3fffcfcff3fcfc0cff0f3fc0fff00cc1
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3033cc03f3000cc030e03c3800f303308030200308ffcd03f343fcdfff34000e
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 717331457
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f333300c0f00330000c03030cc0c03330
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334fcc100334f0c1cccf0f001003040cc1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c49tll c49tlr
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333ccc0f3033ccc033ccc380033003cc030e0c03b300e03308cccd00c0800c200038330e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 717331477
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33070cc100304333ccccf300c10c0f0c330f0cc00330000c03030c0cc3303c
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c0bc30200c0bc0023c00b03020000800cdc03373cc1f33043cc13f3070002
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3b000ef330b0cc233308fcc23c308c0c2f030800c2ccc08f302c03080cc2
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33ccccf3303cc00f3c03cc0cf3000cc330eccc38c30e00c3b030ef0c3b0033
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 717331497
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd03307f33c0030400cd0ccf0303cfc0f3f030000c0303000cc0f33c
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cff0f3003ccf0f3033cc00333c0cc000e003080cc200c3bf033
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 717331557
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c103304303c000c0303000cc0333c
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0033003cc000e00c0800c203308030e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 717339217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc030200308000e0030400cd000c0303000c040c02
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 717347217
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c200380cd00c0c300304302
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 717355217
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33000cc0333003080fcd00c08000e003343ff00030430f0000c030300cfc003cd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 717371237
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e0c080c20c380c13304c3000c303030300fd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 717371257
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f700100c0c3030300c1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c20038f023008302cc080c2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 717371277
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c20038f020c0b302030800203f70fd030403030c0c0cc307002
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 717371297
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330038033030b3023c0b0c2c3f70c103f4c0c00c0c300304302
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 717371337
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e30300c100c0c3000300fd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 717371357
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e030403d00c0c3030300fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 717371377
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3030300fd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 717371437
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc30233f7cfd030bc3c0307c3000c0c3030f00fd
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 717371457
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030f00c1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cf0c2cc08f02030800e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 717371477
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030f30c1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c2003bf020c0b3023c080c2
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 717371497
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc33030bcfd0c0800e03f7c3c0307c3000c0c3030f0cfd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 717371557
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3030f00fd
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 717379217
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c30f0070c1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cf0c2cc08f02030800e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 717387217
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038033c308f02030800e0c080fdc3f40c100c0c30c307302
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 3277395217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30c0070c1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e00cc0c20c0b3023c0b0c2
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 4557395217
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e00cc0c2cc08f02c30b002c3f4002c30403030c00c103f4302
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 5837395217
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00cf033c308f02030800e0c080fdc3f40c100c0c30c307302
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 9677395217
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40c100c0c30f0c003d
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c0330c080c20038c33
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 10957395217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f030800e00cc0fd00c0c300304302
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 12237395217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e00cc00f03f430200c0c3003040c2
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 14797395217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc00e0c080c200cc0fd33f7c3000c0c300307cfd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 16077395217
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fdc3f40c100c0c30f0070c1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc033c0cc00e3c080c2c308c0e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 17357395217
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3f4002c00b0c100c0c3003040fd
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e00cc0c2cc08f02fc0b0c2
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 18637395217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00cc0c2003bc33f3f40fd33f7c3000c0c300304302
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 22477395217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030800e00cc0fd00c0c300304302
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 23757395217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc00e033803303f430200c0c3003040c2
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3277411217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd0fc000100c0c3003c00c1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380ce0c080c20f083ce
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 4557411217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fd00080c100c0c300fc03c1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 5837411217
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0c203f4302030403030c03f00f043c2
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 9677411217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3008030203f0400fd00008030103c0403f0000c030300000400c1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf000cc000f0033c00ce00f380fc20030803c2000380fce
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 10957411217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fd00080c100c0c300fc03c1
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0f0800e0338033
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 12237411217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083c103f43fd0fc0ff000c0c3033c00c1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0f0800e0338033
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 17357411217
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4999ae6aa18a7e6b9aa87a9f7ae6aa01265eb9aa8629f7ae6aa006666b9aa87a9e01deaa01260077aa8629e01deaa1ea48000180000000006018a48000180019801deaa00665eb9aa8
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcc55735cbd93155cd72f64c50ef5cbd00255cd60c4cc50ef5cbd53d43bd72f40030ef583100243bd60c64c50003ba50000000c804cc50003ba553d4000ee940035735831
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106654956200) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x629e01dd559ea7807755600019ac2528009573564200017ac2528126007755600019ac2468003000361200017ac24698a7800050e00000190c08066000050e7a9e00014380090ef5642
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c557357e753d55cd5f9e4c50ef57e79314000df7d4f500037df53d43bd5f9dea7e6b95563314000120c12666b9556629f7ae5559ea7deb9556629f9ae55594f50000483
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79019349334) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440247667901) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6f5c8077ae6a3bd40018000), (unpackWindows 10 3 5 0x93d4f629e093006629ea931466280030000), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106654956200) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79019349334) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440247667901) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 21197411217
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083c103f43f000c0c3003c00c1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 22477411217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc0c203f4302030403030c03f00f043c2
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 23757411217
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc0c203f4302030403030c03f00f043c2
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1997419217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c000e0030803c20033800fd00c0800c1000c0303000f040f02
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 3277419217
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fd0ff40c100c0c3000043c1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03083c200383ce
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 4557419217
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0c200083020f0403030c00c103f43c2
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 5837419217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033803303080fd0c080c100c0c300f043c2
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 8397419217
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c000e0030803c20033800fd00c0800c1000c0303000f040f02
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 9677419217
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00338003300f080f0200308000e0000803c1003f40001000c03030003040302
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 10957419217
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0c200083020f0403030c00c103f43c2
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 12237419217
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020f040fd0ff4ff000c0c3033c00c1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0f0800e0338033
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 14797419217
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000fc000e0030803c20033800fd00c0800c1000c0303000f040f02
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 16077419217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03043c100c0c303004c3d
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03083c200383ce
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 17357419217
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303020c0080302c000b00fd00008c00230f0403c1c0f0400c1000c03030c030400fd
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f00338c3c20003b00ce00f0800c2c0308cf0203c0b0f020fc0b03c2
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 18637419217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3083c2fff43fd3ff430233f43c103f7c3000c0c300307cfd
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300fc03303383ce30cfc3f
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 21197419217
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083c103f43f000c0c3003c00c1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 22477419217
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303080fd0c080c100c0c300f043c2
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 23757419217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303080fd0c080c100c0c300f043c2
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1997427217
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce03f430200c0c3003040c2
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 3277427217
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e03083c203380fd000800100c0c300304302
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 4557427217
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e03380020c080c100c0c3003f40c2
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 5837427217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce03f430200c0c3003040c2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 8397427217
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce03f430200c0c3003040c2
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 9677427217
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e03083c203380fd000800100c0c300304302
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 10957427217
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e03380020c080c100c0c3003f40c2
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 12237427217
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce03f430200c0c3003040c2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 14797427217
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce03f430200c0c3003040c2
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 16077427217
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0f0800e03380fd0c08c0100c0c3003040c2
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 17357427217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c02c3040fd00c0c3003070fd
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033cf08fc2030b0c20f0800e
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 18637427217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf080c2c308f020c0b302fc08cfd03f70fd030403030c3c30c307cfd
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffc3300ccc3300fcfce0f3b3ce0338fc2ff0800ec33bfce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 21197427217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083c103f43f000c0c3003c00c1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0f0800e0338033
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 22477427217
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce03f430200c0c3003040c2
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 23757427217
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce03f430200c0c3003040c2
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 717435237
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c30800e3c0bf020308033
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 717435257
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c02c3f703d03f40020307cccc007c0c00c0c3033330c1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f300380c2c308f020c0b302fc08033
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 717435277
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f4302f3300c100c0c3033330c1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3003b00efc080c2c308033
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 717435337
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf303f0c0c3303ccc00c30330c0c0300c0c0f0300f0c
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303800c203308000e00ff40ffd0030400fd033f40302
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3003cc0cf300fcc033303c380033030cc0f33
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 717435357
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0303cf00cfc03ff00ccc03f30000c030300f0c030f0
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3d0ff3000c1000f43ccc0cc303f0c0c33033cc
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303800c203308000e00ff40ffd03cf400fd033f40302
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3003cc0cf300fcc033303c380033030cc0f33
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 717435377
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc30e030800e00cc0c103f4c0c00c0c303330302
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 717435477
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c080fdc3f4302f3f00c100c0c3033f30c1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f038033030b0c2003b033
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 717435557
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3000cc03f3003080ffd00c08000e003f43ffc0030430fc000c030300cff003fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 781283217
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33030800e03040303004302
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 845283217
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0c2cc08f02c30b002300b0c100c00c10008302
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 909283217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc0c200c00c10c0800e
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 2317283217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00f08000e00338030203c0800c1000c000f000f0400c2
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 3597283217
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc000f0003800c200f0800ce00c0803c1000080001000c000f0003040f02
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 15117299217
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33403c1000340001000c03030003c000c1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ce000cc03c200c080f0200308000e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 15117307217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003800c200f0800ce00c0803c10033400f0000c03030003040f02
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 15117315217
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003800c200f0800ce00c0803c10033400f0000c03030003040f02
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15117339217
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00ce000cc03c203c0800c2000380c0200f0400cd00c0400300c0c000f0003040302
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15117347217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003800c200f0800ce00c0803c10033400f0000c03030003040f02
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 15117355217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18ad8def7f062b6f7bdfc000a3f998b062b6000dfc18ad806f7f0000c3e662c000a0f998b0000000006018ad800018001980026ea00033f998b0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3314f7bf9b68c5006fe6d331437bf9b68c50defe6d3314000f9b68c50003e6d0001ccc646400301379310001ccc6544cc5006fe6d
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x51800255780663f99546000dccc592800a013764a000c000d84800026f2a1a00000190c080006632302019800014380660f99546
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3314f7f379c1463dfccab331401f379ccc50dfcde7019837f32ac1460dfccaba314000369c066007ccab051801f32ac0663dfccab
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877515506819) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801725800045) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3dfc1bf801f1fcc8f99026fccc5ef78def00de00240018000), (unpackWindows 7 3 5 0x5014600cca31466280030000), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877515506819) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801725800045) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 15117379217
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc007f0f03c00430f0000c03030003c0f0f0
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f7f03d00f04303d3c0f400fd
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c141tll c141tlr
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc033f00cc00ce3c03bf00e000cc000e0030803c200c0833fd3cff7f3fd03c08300e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 15117387217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd00c08c0fd00f0400fd00ff430f0cc3c33030000c03030003c000c1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03fcc3380033300cf300e00338000e0030803c20c03830ce
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 15117395217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f403c1003f430fdfc0c000f0000c030303c0c000c1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc003f0c0fcf03f0003800ce03c0800c200f080033
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 15117419217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003800c200f0800ce00c0803c1003f400f0000c03030003040f02
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 15117427217
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003800c200f0800ce00c0803c1003f400f0000c03030003040f02
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 16397283217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000fc000e0030803c20033803c100c083001000c000f0003040f02
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 17677283217
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0b0302300080002c00083002c0f0700c100f0700f0000c000f000304c3c1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f00338c3c20003b00ce00f0800c2c0308cf0203c0b0f020fc0b03c2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 18957283237
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f000cc30330003800c200f0800ce00c0800c100f04000c000c000f0003300f02
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 18957283277
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f0033803c200038003303c0803c100c0800cc000c000f00030400c2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 18957283337
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330ccc0c30f0cfc3000c30300f000c03300fc3c0c
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e03380c20f0800e03043c10f30fccff30302
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccf33fccfc3300ccc330ccc0f3
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 18957283357
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00330c0cc000e0030803c200338030200f040c0200c040030003c000cc003040f02
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 18957283377
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f0033803c200038003303c0803c100c0800cc000c000f00030400c2
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 18957283397
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3ce00ccc33003830e0c080c20f080ce
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03f33cfcf33ccff3303cc3f3
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 18957283537
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3083c20f07ffc03043020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300fc03303383ce30cfc3f
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 18957283557
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f0033803c200038003303c0803c100c0800fc000c000f00030400c2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 18957283577
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f0033803c200038003303c0803c100c0800fc000c000f00030400c2
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 18957283597
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe03380c20f043020f08cfcf3f03f000c00f003f00c1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30ffc3300ccc330fcfc3f
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1101283217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380330c0803003040c2
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1165283217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380330c0803003040c2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 1229283217
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3000cc00f300fcc00c2000c000c100c08000e
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 285283217
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380030c0803003040c2
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 733291297
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000300cd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 733291457
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030800e30040c100c0c3000f00cd
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 733291477
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3000f30c1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cc0c20c0b3023c0b0c2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 733291497
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033403c00c0c30f0c303c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330038033c0cc0c20c0b3023c0b0c2
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2013315217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 3293315217
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c302030800e03040cd00c0c300004002
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 5853315217
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030800e00cc0cd00c0c300304302
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 14813315217
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0cd00c0c300304302
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 16093315217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c303004302
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 18653315217
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd33340c100c0c30f0c30c1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300fc00e3c080c2c308033
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 733371237
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000c133fc0300c0cc303f30303c03030000c0c0300ccc0c3f0
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030cc000e00c380f0e033f403020cf043fc1003f400c2
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 733371297
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330038033030b3023c0b0c2c3f70c103f4c0c00c0c300304302
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 733371477
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030f30c1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c30800e00cff020c0b3023c080c2
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 733371497
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc33030bcfd0c0800e03f7c3c0307c3000c0c3030f0cfd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 5853379217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e3038c3d03f7c0100c0c300304302
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 8413379217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e3038c3d03f7c0100c0c300304302
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 18653379217
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0040c100c0c30f0c0c3d
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3ff038033030800e3038c33
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 5853387217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e303803303f430200c0c3003040c2
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 18653387217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc233f7cfd0c080c100c0c30f0c00fd
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc33303bc0e00cfc33
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129
