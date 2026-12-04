import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c181M : Machine 4 := unpackMachine4 2013395217
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf043fc133fc000c10c3043f30303c03030000c0c0300ccc0c3f0
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c0033030cc300f00038030e033f40302003080f0e
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 3293395217
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30c0070c1
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038033c0cc0c20c0b3023c0b0c2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 5853395217
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00cf033c308f02030800e0c080fdc3f40c100c0c30c307302
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9693395217
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40c100c0c30f0c003d
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c0330c080c20038c33
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 14813395217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc00e0c080c200cc0fd33f7c3000c0c300307cfd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 16093395217
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0e030800e00cc0c103f4c0100c0c30f004302
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 18653395217
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00cc0c2003bc33f3f40fd33f7c3000c0c300304302
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 733435237
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff30038033fc080c2c30b033
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 733435257
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c02c3f703d03f40020307cccc007c0c00c0c3033330c1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f300cf0c2003bf02cc08f02030b033
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 925283217
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc0c200c00c10c0800e
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 99691297
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 163691297
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0020c080c200040c100c0c3000300cd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 227691297
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030803e03040cd00c0c300030002
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 291691297
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 419691297
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 483691297
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0020c080c200040c100c0c3000300cd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 547691297
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030803e03040cd00c0c300030002
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 611691297
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 739691297
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 803691297
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030803e30040c100c0c3000300cd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 867691297
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000330c1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c200f8f023008302cc080c2
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 931691297
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200f803303040cd00c0c300030302
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1123691297
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1187691297
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1251691297
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000f80033003cc00cd00c08000c000c030300030400c2
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 99691397
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 163691397
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0020c080c200040c100c0c3000300cd
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 227691397
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030803e03040cd00c0c300030002
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 291691397
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 419691397
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 483691397
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0020c080c200040c100c0c3000300cd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 547691397
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030803e03040cd00c0c300030002
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 611691397
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200f80c100c0c3000300cd
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 739691397
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 803691397
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302030803e30040c100c0c3000300cd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 867691397
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3000330c1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e00cc0c20c0b3023c0b0c2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 931691397
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200f803303040cd00c0c300030302
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1123691397
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1187691397
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200f80c100c0c3000300cd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1251691397
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000f80033003cc00cd00c08000c000c030300030400c2
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 163691497
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3000f00c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200f8f023008302cc080c2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 227691497
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0c200f8f020c0b302030800203370cd030403030c003cc307002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 291691497
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00f0c23c080c200f830203370cd030403030c003cc307302
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 419691497
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 483691497
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e030400d00c0c3000f00cd
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 547691497
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 739691497
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30403c00c0c30f0c303c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200f8f023334302cc080c2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 803691497
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0040c1c30403c00c0c30f0c303c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c30803e30f8f023334302cc080c2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 867691497
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3000f30c1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 931691497
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0c200f8c3303040cd00c0c3000f0302
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1123691497
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c0c3000f00cd
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1187691497
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303f80c200f8cfe0337c3c030403c00c0c3030f0302
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 99691597
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c0c3000f00cd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 163691597
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302030803e030400d00c0c3000f00cd
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 227691597
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c0c3000f00cd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 419691597
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc03ff000fc0ffc0003c033f030f00f3c00330000c0303003cc033f0
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0f3e000f8033e0030c03020030803cd0330400cd03f340cc2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 483691597
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0030c0c0200c0800c200c0400c1000c03030000f000cd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 547691597
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c0c3000f00cd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 611691597
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc03330000c030300f0c03f30
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30403fc03ff000fc030f0033c03cf00cfc
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e03308003e030f803020333403cd03f3400c2
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc300f0c0f030000c0c0300c0c00c3
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 803691597
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337c0d0337cc10304cc130340fc00f303c33c0030c0c0c30f3c30fc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cff3e03cfcf30cf80c200fbfcd0f34fcd0c08f3e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 867691597
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c1033403c00c0c30f0c303c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccc3e0c080c200fbc3e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1251691597
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc00c2000f800f30030400cd000c03030000f00302
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 35699217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80020c080c2030400d00c0c3000040cd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 35707217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3e0c080c2030403030c00cd
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1315715217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c200f80cd00c0c300304302
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 2595715217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c302030803e03040cd00c0c300004002
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 3875715217
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c080c200f80cd00c0c300304002
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 5219715217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 5283715217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c302030803e03040cd00c0c300004002
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 5347715217
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8003033400200c0c300304302
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 5411715217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5539715217
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 5603715217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c302030803e03040cd00c0c300004002
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 5667715217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8003033400200c0c300304302
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 5731715217
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 5859715217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 5923715217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c303004302
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 5987715217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c0c3003040cd
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c20c0b3023c0b0c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 6051715217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33003c03e00ccc33033430200c0c3003040c2
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 6243715217
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 6307715217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 6371715217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc000f000cc00f300fcc03020030800c1000c0303000334003e
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 7715715217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c200f80cd00c0c300304302
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 8995715217
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c302030803e03040cd00c0c300004002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 10275715217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c080c200f80cd00c0c300304002
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 11619715217
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 11683715217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c302030803e03040cd00c0c300004002
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11747715217
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8003033400200c0c300304302
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 11811715217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 11939715217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 12003715217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c302030803e03040cd00c0c300004002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 12067715217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8003033400200c0c300304302
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 12131715217
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0cd00c0c300304302
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 12259715217
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 12323715217
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c303004302
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 12387715217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c334002c00b0c100c0c3003040cd
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2cc08f02030803e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 12451715217
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33003c03e00ccc33033430200c0c3003040c2
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 12643715217
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 12707715217
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0cd00c0c300304302
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 12771715217
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc000f000cc00f300fcc03020030800c1000c0303000334003e
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 14115715217
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80cd00c0c300304302
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 15395715217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c200f80c100c0c3030040cd
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 16675715217
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0c200f8f020c0b302030b002c334002c30403030c00c10334c02
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 18019715217
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08fcdff343cd03370cdcf34cc103070c133c0030c0c0c30f3c3cc1
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff00ff3e300c03fccf803e0cf80c23c0bf02c308f3e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 18083715217
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c30c0070c1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e300c0c20c0b3023c0b0c2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 18147715217
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e300c0c2cc08f02c30b002c334002c30403030c00c10334302
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 18211715217
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff003300c03e030b0c2000f302c334302c30403030c00c10334f02
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 18403715217
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fc03e0c080c2000c00d033400100c0c300304002
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 18467715217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 18531715217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 18659715217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340c100c0c30f0c30c1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300ff0c2cc08f02030803e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 18723715217
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc337c0100c0c30f0c00c1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f8c3300ff0c2cc08f02030803e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 18787715217
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c334002c00b0c100c0c3003040cd
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c2cc08f02fc0b0c2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 18851715217
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e30cfc33033430200c0c3003040c2
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 19043715217
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0cd00c0c300304302
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 19171715217
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3300ffc3f00f830203080c100c0c300334c33
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 20515715257
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300080002c000800cdc0f04c3c1c033700c13000400c1c03c000300c0c000f00c03003c1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00fec03f8c3c200f0b03c2000f800c233c083f0203c080302c0c08c302c3c0b00c2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21795715217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80cd00c0c300304302
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 23075715217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80cd00c0c300304302
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 24483715217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc03e0c080c2000c00d033400100c0c300304002
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 24547715217
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 24611715217
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 24739715217
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd03f340cc10ffc000c10033430f00f3c00330000c0303003cc033f0
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff03f0c003f033fc0f3e0030c003e003080cc200cf803c3
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 24803715217
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030200308003e0030400cd000c0303000c040c02
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 24867715217
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 24931715217
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc03330000c030300f0c03f30
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf800c2033080fcd003340ccd00f340302
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c303c0c00c30330c0c0300cf80f3e0000c0303
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0cff00ffc0f3f000fc0c3f00cfc00ff
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 25123715217
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30230340cdc3340c100c0c3030070c1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cc0f3c3cc03e3c080c2c30b03e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 25187715217
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ccdf3340c100c0c30f0c00cd
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300fc0f300f8c3ef0f8cf3
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 25251715217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f300308003e003cc00cd000c03030003040302
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc30ff000fc303f003fc03ff
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 25571715217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3000fc003e003cc03f3003340302000c030300030400c2
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 35731217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10f3c033f00ffc00f30000c0303000cc030f0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e03308003e00cf803020033403cd03f3400c2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 35739217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e0300803020030800c1000c0303000c0400cd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 35747217
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3e0c080c2030403030c00cd
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 99755237
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0cfc0ff003c30f000c303030c0cf0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304fcc03070c133303cc30300ccc3333cc
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308302cc08f02c3343cdcf04fc103373cd
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c3fe0c0f3030cfb33e0f0b3c200f80fe
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 99755257
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303f0cfc0ff003c30f000c303030c0cf0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373c13f0700dc304cc13f3300103043c1
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b3023c080c2c008c020f373cd0008302
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303ccf80fecf0803e0cf83fe
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 99755277
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33333f03fc0c0cc3c0cf000c0c3003c03f0
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f373c103070c10f04fc1
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3083c2cf08f02c008302cc080c2
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cff8303cc0f0fe0cfb33e03f83fe
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 99755297
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c10c03000c1c030400f0000c300300c0c300f0
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0b030230c0b00cdc0f04c3c1003340302
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f08c0c200f0800c2c3c08cf020fc0b00c2
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c0c0303c0c0f00fe000fb003e003f8c003
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 99755477
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c1c030700f0000c03030003c0303c
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0bc0023c0080002f0f0400cdc03370002
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c318tll c318tlr
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c0c0303c0c0c00fef0f08003ec03f803c20030b00c2f3c0bc30203c0b0f023fc0b03c2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 163755217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80cd00c0c300304302
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 227755217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80cd00c0c300304302
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1571755217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033430200c0c3003040c2
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 2851755217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f030803e0c0c0cd000800100c0c300304302
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 4131755217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c200f8303033400200c0c300304302
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 5411755217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c03e000c303033430200c0c3003040c2
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 7971755217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c3033430200c0c3003040c2
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 9251755217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f030803e0c0c0cd000800100c0c300304302
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 10531755217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0c200f8303033400200c0c300304302
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 11811755217
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c03e000c303033430200c0c3003040c2
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 14371755217
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c3033430200c0c3003040c2
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 15651755217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c200f830303040cd00c0c303004302
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 16931755217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08002c008c02c3040cd00c0c3003070cd
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03030f0c300f83033c080c2c30b303
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 18211755217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308302cc08f02c3040cd00c0c3003070cd
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03030f0c3300c30300f8003c00f303
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 22051755217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c3033430200c0c3003040c2
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 23331755217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c3033430200c0c3003040c2
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 24611755217
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c3033430200c0c3003040c2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 419755217
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400cd0f3c033f00ffc033300fcc00c30000c030300f0c030f0
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303c0c0c3e00cf80f3e003080cc200f340fcd00c08003e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 483755217
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3000351201940001239566000048e00000190c08d050e9275984143a49d64000524e3025598000e8940000e927190194000e896cc4800018000000000600ca480001800000000c8040650e92759
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20ab0074933000c01d24accab007493332ac000d948d050074b4a841401d2d2a0ab000365284203a494e80680e9253a34203a494ea108524e82a01a1493a0a8d08524e82a000c3a494e80650074b4a
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891611178) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a480018000), (unpackWindows 11 3 5 0x10558cab421034200341566420a341403280030000), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891611178) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 547755217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30300c0800c2000f800cd000c03030003040c02
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 611755217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd0cfc03ff0003043f300c3c03c30000c030300ccc03cf0
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0303cf800030300c003e030f800c203f34030203308033e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 739755217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f33003080fcd00c08003e003343ff00030430f0000c030300cfc003cd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 803755217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10030430c10cf0433f0000c030300c3c03ff0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300cf80f3e00ccc00c200f340fcd00c08003e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 867755217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3040cd00c0c3003070cd
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc03ec308cc2f30b03e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 3491755217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008302000b002300b0c1033700100c0c3003070cd
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f3ccff3333cc03e0ccc0c23c0bf02c30b333
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4771755217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08002c008302c3040cd00c0c3003070cd
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ff3333cfcf30ccf333030b0c200f8f33
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 6051755217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308302cc08f02c3040cd00c0c3003070cd
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3f0cc33300fb03330cf333
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 9891755217
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc0f0ccc0c200f8cf30008c0d033400100c0c300304302
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 11171755217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c3ccf00f0c0f800c2000f803330300800cd0c334f030000c03030003040302
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 12451755217
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0cccc33f0cccf300f830203080c100c0c300334033
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 16291755217
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00100304fff0fcfc03ff0fffc3f0f00cfc3f030000c030303c3c0f3f0
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd3cf34f0cdfc03400cdfc3343fc13ff04f3c1fc30433c1fcf07ffc1
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3e3fcf8f33e3c0f8333e03cf8030200308ffcd03f343fcdfff34003e
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcff3f03cfc3f3f3c3fcf03f0ccfc33f303ccc30f30ffccf33f
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 17571755217
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c00bc02c3040cd00c0c3003070cd
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f0fcf33fccccf300f8333fc080c2c30b333
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 18851755217
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc03ef0cc333033430200c0c3003040c2
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 22691755217
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0ffc000c1033043cf0000c030300c3c033f0
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33080302003080fcd0f33403cd0cf343fcd
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3cf30cfcc0f3300cf80f3e00ccc30f3
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff3f00cfcf33f03cfcf0ff
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 25251755217
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc33ff03ffc30ff03fccf03f00ffc033300308003e0033400300c0c000c100c0830f3
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1059755237
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf00fc33303cc0c3000c30300cc00f0
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303cccc30f0cc030c0c0c300cc
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f020f373cd0c08fc103343c1c304cc1cf070cd
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc0fe0ff833300f833ec3083c2cf0b33e
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1059755257
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330ccc3030f0c03330f033c0f3000c0c3003c0ff0
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc34fc1003700dc3043c1c00730103073c1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3083c2cc08f02030b002300b3cdc3343cd0008302
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc33303f83fe00f833eccf8033
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1059755277
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fc103370cdc3043c13330fcc03073c1
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0c20f0b3c2cc08f02000b0020c080c2
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1059755297
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x198000e8940660deba253312f5bd7600000003201000149c4804cc48074b4c3312f5d2d300000e9389800000000600cc480001800000ba4e260cc4806f5d8
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x626c37adf4d89b2deb7d3000c01d26cc0033d749b3626c000df4c003527161201983a4d318066000048e00000190c080004e24302000c000d8480662e934c6
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27428567589) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf5d003a2e931d2749c5eb7806f5bd637ac0018000), (unpackWindows 4 3 5 0x19866240030000), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27428567589) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1123755217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0ffc000c1033043cf0000c030300c3c033f0
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300cf80f3e00ccc0cc203f34030200308003e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1187755217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c10033433f0000c030300c3c03ff0
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0f3e00ccc003e00c0800c203308033e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1251755217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400c10033403cd0f3c033f0000c030300c3c03ff0
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f300cf80f3e003080cc2000f80333
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 99771297
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb003030b3023c0b0c2c3f70c103f4c0c00c0c300304302
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 163771297
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f400100c0c3030300c1
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0c200f8f02c008302cc080c2
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 227771297
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c30803e3c08302cc080c2c3f70c103f4c0c00c0c300304002
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 291771297
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300300f8003030b3023c0b0c2c3f70c103f4c0c00c0c300304302
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 419771297
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030c080c200f80c100c0c3030300fd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 483771297
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c302030803e30040c100c0c3030300fd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 547771297
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030330c1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0c200f8f023008302cc080c2
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 739771297
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb033030b3023c0b0c2c3f70c103f4c0c00c0c300304302
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 803771297
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03ec0f80c2cc08f02c30b0fdc3040fd300403030c0c0c0304302
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 867771297
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030330c1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0c200f8f023008302cc080c2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 931771297
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fdc3f40c100c0c3030330c1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cf0c23c0bf02030803e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 1187771297
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03ec0fb0c23c080c2330830203f70fd030403030c0c0cc307302
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 163771497
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c0040c100c0c3030f30c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03030b0c200f8f02f008302cc0bf02
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 227771497
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030f30c1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0c200fbf020c0b3023c080c2
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 291771497
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fdc3f40c100c0c3030f30c1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00f0c23c0bf02030803e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 419771497
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030c080c200f80c100c0c3030f00fd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 483771497
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03030803ef3f40fd33f430230f7c3c0307c3000c0c3030f3c3d
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 547771497
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e030bcfd0c0803e03f7c3c0307c3000c0c3030f0cfd
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 739771497
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef0cc30233f7cfd030bc3c0307c3000c0c3030f00fd
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 803771497
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f80c2f3f430200f80fdf0040c130f003030c3c30f0f0cfd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 867771497
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030f30c1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0c200fbf020c0b3023c080c2
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 931771497
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c080c200f80c100c0c3030f00fd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1123771497
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc33f3f430203080c103f4c3c00c0c30f0f0cfd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1187771497
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33030803e33f80c103f4c3c00c0c30f0f0302
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 35779217
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e00f8c3e0c08cfdf3f40c2f0f40c130f7c3000c0c30f0040fd
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 35787217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0c080c200f80fd33f7c3000c0c300307cfd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1315795257
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fdc304cc103f700c0004c3000c303033c00c1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf00f833eccf8f020308302000b002cc0b0c2
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1315795357
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c33e303c0c20ff430200f8cc130040c133c0030c0c0c30c0300fd
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1315795457
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fdc304cc103f703c3004c3000c303033c00c1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333f03e0cfb33e030b0c20c0b3023c0803e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2595795217
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c30c0070c1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0c200f8f023008302cc080c2
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3875795217
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc30803e3c08302cc080c200080fdc3f40c100c0c30c307002
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 5219795217
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0fc308f02030803e0c080fdc3f40c100c0c30c307302
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 5283795217
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3000070c1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec00c0c20c0b3023c0b0c2
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 5347795217
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00fb003030b3023c0b0c200080fdc3f40c100c0c30c304302
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 5411795217
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f000f003c308f02030803e0c080fdc3f40c100c0c30c307302
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 5539795217
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f030803ec00c0fd00c0c300304302
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 5603795217
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c200fb00303040fd00c0c303004302
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 5667795217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec00c0c20c0b3023c0b0c2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 5731795217
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f000f003300c30203080c100c0c3003f403e
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 5859795217
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc0fc308f02030803e0c080fdc3f40c100c0c30c307302
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 5923795217
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03ec0cf0c23c080c200f830203f70fd030403030c0c01c307302
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 5987795217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec0cc0c20c0b3023c0b0c2
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 6051795217
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0fd0c0b0c100c0c3003040fd
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33f0cc03efc080c2c30b033
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 6243795217
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0c080fdc3f43fd03070c100c0c3033c0cc1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c033c0cf00f00f833e3c080c2c30b33e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 6307795217
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03ec0cccc2030b0c200fb302c3f4302c30403030c00c103f4f02
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 6371795217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00c2000f800fd000c03030003040302
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c300f0033c0ff3003cc30f300fcc000f
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 7715795257
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e303c0020c080c200040c100c0c3000300fd
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 7715795357
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e303c0020c080c200040c100c0c3000300fd
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 7715795457
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c302030803e30040c100c0c3000f00fd
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 9123795217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fd03070c100c0c30c00403d
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc30803e300cf023008302cc080c2
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 9187795217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0f40fdc3f70c100c0c30030403d
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e300c0c20c0b3023c0b0c2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 9251795217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c0f40fdc3f70c100c0c30030403d
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300c03e3c080c2c308003
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 9443795217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c200f8c0300f40fd00c0c300304302
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 9507795217
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c200f8c0300f40fd00c0c300304302
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 9571795217
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03e0c080c2300c03d03f400100c0c300304002
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 9699795217
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40c100c0c30f0c003d
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c03ef3f43020308c33
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 9763795217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0040c100c0c30f0c003d
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303cc3e0c080c200fbc3e
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 9827795217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c30403d00c0c30030703d
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc30803e30cff020c0b3023c080c2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 9891795217
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c0c200f8c3300f40fd00c0c300304302
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 10083795217
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c200f8c3300f40fd00c0c300304302
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 10211795217
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0033c003e00c0800c20c0cc003d003f40301000c03030003040c02
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 10275795217
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0c200f80fd00c0c300304302
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 11619795217
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 11683795217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f030803e000c0fd000800100c0c300304302
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 11747795217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c200f800303f400200c0c300304302
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c426M : Machine 4 := unpackMachine4 11811795217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 11939795217
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 12003795217
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f030803e000c0fd000800100c0c300304302
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 12067795217
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c200f800303f400200c0c300304302
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 12131795217
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f03f430200c0c3003040c2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 12259795217
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 12323795217
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0c200f803303040fd00c0c303004302
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 12387795217
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c008c02f0080fdc3f40c100c0c30c304002
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cc33f0cc00f00f8033fc080c2c30b033
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 12451795217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00ccc33f0cc30203080c100c0c3003f403e
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 12643795217
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 12707795217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03f430200c0c3003040c2
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 12771795217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c03f3000cc00f303fcc03020030800c1000c03030003f4003e
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 14115795217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0c080c200f80fd33f7c3000c0c300307cfd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 15395795217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0f8c3f00f83020308c3e33f40c103f7c3000c0c30f007cfd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 16675795217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0c200fbf020c0b3023c080c2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 18019795217
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4cc1f3040fd33c3cf000c303030c00c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0cf8f3e0c080c200fbf3e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 18083795217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd000b00203070c100c0c30c0040fd
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc30803ef00ff020c0b3023c080c2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 18147795217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3003040fd
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00c0c2cc08f02fc0b0c2
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 18211795217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0fd0c0b0c100c0c3003040fd
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00c03efc080c2c308003
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 18403795217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0c200fbc0330f40fd00c0c300304302
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 18467795217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30f80c200fbc3ef3f40fd33f7c3000c0c300304302
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 18531795217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030803ef00c0fd00c0c300304302
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 18659795217
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03e0c080c2f0cc0fd33f7c3000c0c300307cfd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 18723795217
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcc3e030803ef0fbcfd03f4cfdf00403030c3c300304302
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 18787795217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3f4002c00b0c100c0c3003040fd
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef0cc0c2cc08f02fc0b0c2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 18851795217
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f030803ef0cc0fd00c0c300304302
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 19043795217
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f030803ef0cccfdf3f40c100c0c3003f4302
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 19171795217
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0fc30203080c100c0c3003f403e
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 20515795357
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fc0c0200c0800c200c0400c1000c030300033000fd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 20515795497
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c080c200f80c100c0c3003f00fd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 21795795217
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0c200f80fd00c0c300304302
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 23075795257
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c0040c100c0c3030330c1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fec3f80c20c0b3023c0b0c2
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23075795457
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c103f4cfd30f3c3c00c0c30f0c3c01
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3e030803e30f80fe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 24483795217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e0f0cc3f03f430200c0c3003040c2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 24611795217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e0f0cc3f03f430200c0c3003040c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 24739795217
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc080cc1003f40ffd0cfc03ff0000c0303003cc000c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc00ff0cffc0fff00f0c0fc303308003e03cf8303f
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 24931795217
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3308003e00c080cfd03ff400c20030433f00ffc03c30000c030300fcc000fd
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff033fc3f3f003fc33ff0c0fc03c303f0c0c0303cf8000303c0c3c3f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 25123795217
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e00fcc3ffd00c0800c2003f430fd000c030300030433fd
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff0c0fcf03f003fc03ff
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 25251795217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc33ff03ffc30ff0c0fc00ff00ffc03f300308003e003f400300c0c000c100c080ff3
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 25571795217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f003fc003e00fcc0ff3003f40302000c030300030400c2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 2595811297
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x618c0000c080000eb19190198000ea94c6300003023312000dd512e5000020100000000600cc48000180000c01d62c00000003201
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x625c000143d8970004b2a019801d53180030eb164a019800012392eb000061275980000c080000064302000158c8c080030003612
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076001891074) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 10 3 5 0x12eb312e75980330cc4d986618c63180030000), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076001891074) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 3875811297
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1463000030200003ac64640660003aa5318c0000c08cc4800375400000000600cc48000180000c01d62c00000003201
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625c000143c06600754c6000c3ac5928066000048e4b940000c080000064302000158c8c080030003612
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1967900328706) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312e01989728cc4b946518c63180030000), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1967900328706) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 7715811297
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbce8640670003ba50000000c804ce4814d85c3392a5361700000ef3a193392a529b00ce4800a6c033920529b0000300779b800000000600ce48000180000ca6de6e0ce4800385c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c98014a5377260a5294ddc98000050f000c3bcdd4800336f3752726000294dc0030003712019c01dd3380005e74302019ca536e940000064302019c000123806729b74ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27650218917) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa6dc03bb6f31de6a5340a6a94a029400280018000), (unpackWindows 4 3 5 0x19c67240030000), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27650218917) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 8995811297
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x341205299240680003ca5341200299240000f35b193412a53e59000000032010000fcd6c64d048003964000c01e6b0000329f9ac034360529ec0000000018034120000600d0d800a7b03436a529ec0d04814f964
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8264a5294fe099000a53f826405294fc0033f3585a01a0a7e53580030f3585a8264000143c068294cda6000c000e048068014cda600019ad8c08068014fced01a0a53f3b4000006430201a0000123806800794d6
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894604453449) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa7e403cbf351e6aa53c0a7a94a029400280018000), (unpackWindows 4 3 5 0x1a068240030000), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894604453449) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 10275811297
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x660c0000c080670003ba5318c0000c0b06300003023392000e170000000320100000000600ce48000180000c01de6e00000ef3a19
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c98000050f3392002990806700774ce000c3bcdd48003000371200000190c080005e74302019c0001239c960000c2a
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291711415042) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 9 3 5 0x2598019ce4b0ce4b306c18c63180030000), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291711415042) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14115811297
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce4e5b96c04c1796e5b00ce480796c04c1601e5b0170580796c05c16000060000300779b800000000600ce480001804c16000060000365b79b8
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100003bce8657058f2d8644c16dcb6191705b72d8644c16000e19170580038643392000e170ce48f2d85c3392dcb61713058f2d864
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582131025600) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x64302000179d0c0a0b80f2dcad7260dcb72b60b8372dcad7260000f2b60b80003cad019c000ee940670f2dba5019cdcb6e95c980f2dcad
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c9865b95b782e196e56de0b8000058f726001e56de0b800795b7000c3bcdd4800336f3752000c000dc4806700774ce019d96dd339c98000058f
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648853134) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57621017) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32dc8079cb6e01ddb798ef36e5a3cb40018000), (unpackWindows 8 3 5 0x82e0e4c00672e0b4c1667240030000), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582131025600) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648853134) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57621017) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15395811297
noncomputable def c472tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d28cf8df582d84a33e37d6000060038df5858b60055b98d162d87d56e6340001a33e37d6162d80e32663458b60f8c998d0b629000015100000000000c00658b000003009a6a40000544162d856326634
noncomputable def c472tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6268df266746269a37c999d189a6000266744962c05633d80b626000266749a698000999d189927d58df589a649f5637d6162d27d58df589a64a33e37d6000067d58df582d849f5637d60658b0158cf60
noncomputable def c472tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432737500061528) c472tllll c472tlllr
noncomputable def c472tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x269a68cf6e6742d898055b99d0b6268cf6e6746269800db99d269a60036e6746269a33db99d189a6563266749a69958c999d189a63e3266746269838c999d269a60e3266749a698f8c999d0b6260036e674
noncomputable def c472tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1258b0000d88c1962d58cf623125a55637d58049694f8df560065a55637d5801962c0003623065a50e37d5804969438df560189a67d56e6749a698055b99d0b6267d56e6749a699f55b99d065a53e37d580
noncomputable def c472tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432821056759412) c472tllrl c472tllrr
noncomputable def c472tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679114020382324) c472tlll c472tllr
noncomputable def c472tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xe37e01900000f8df806400000000c4012d83400001006699d000004019a67400002434b6260158cf986269805633e60658b8df5588c1962c00156231258b0005588c4962e37d5623269a60158cf98
noncomputable def c472tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a63e37e0499a698f8df812562d83e37e0491962cf8df8125258b3e37e0492d898f8df812664965633e32d9a674056324f4b4965633e32d0065800038cb401965633e32d6125958cf8cb6699d7d58c93d
noncomputable def c472tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1446502425) c472tlrll c472tlrlr
noncomputable def c472tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1899d5637c9559a67558df2555899d3e37c9556267438df2556699d0e37c9559a674f8df255669a65637e0496267400002554b6265637e0494962d58df812562d85637e0496269958df8126699d00000955
noncomputable def c472tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb60d00055b8d6267400156e35899d5633db8d6267400036e36699d0000db8d9a67558cf6e36699d0158c97d2d835f56325f6699d8cf8c97d9a67400e325f4b60d8cf8c97d2d834056325f6699d7d58c97d
noncomputable def c472tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200166954551677) c472tlrrl c472tlrrr
noncomputable def c472tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111649121361993) c472tlrl c472tlrr
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 322755353630860) c472tll c472tlr
noncomputable def c472trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d8000563a56269800158e9589a65633d09958b6158cf4264b6265633d0999a69958cf4264b4968df563956125a37d58e56699d8df55b8d2d83637d56e35899d8df55b8d0065a37d58e5664968df56395
noncomputable def c472trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x264960158cb3e2d259f5632cf8b4960158cb3e9925a37e094b962d8000129366125805632cf801968df8252e2d25a37e094b8019600000b0e0000000c4180800008df80602000180003584984968df8252e
noncomputable def c472trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679111639262117) c472trlll c472trllr
noncomputable def c472trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1960038cb7e2d25800e32df989a6000129761962e37e04989258b8df812629a6980004a5da69925633d6421962e33d04988b6125633d64299259f5632cf962d25633d6426264958cf5909258b8cf41262
noncomputable def c472trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x184967d58cb7e99259f5632df801967d58cb7e6125805632dfa64960158cb7e2d259f5632dfa64968cf8cb7e0065805632df8b4968cf8cb7e9925800e32df801968cf8cb7e6125a33e32df8b4960158cb7e
noncomputable def c472trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427254760393598) c472trlrl c472trlrr
noncomputable def c472trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427256859642686) c472trll c472trlr
noncomputable def c472trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb6125637d6826264958df5a0800065637d68262648f8df5a0a69923e37d68258b4958df5a0800063e37d68258b48f8df5a0989920e37d68258b4838df5a08b6120e37d6829a64838df5a08b6123e37d682
noncomputable def c472trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a60e37dd279a69838df749d89a600001d279a69a37e04a6962d800000d0f9a6980000749d62d88df8129a2d89a37e04a6989a68cf4129a58b6233d04a68b6268cf4129a9a69a33d04a6989a68df8129a
noncomputable def c472trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679027186062978) c472trrll c472trrlr
noncomputable def c472trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x162d80158cd3f58b61f56334fcb6267d58dd272d8980563749e69a60158dd279a699f563749e69a60038dd272d89a33e3749e69a65637dd279a698f8df749d89a65637dd272d89800e3749e69a68cf8dd27
noncomputable def c472trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x189a68df55d6f9a69a37d575be69a600055d6f2d898001575bd89a600055d6f2d89a37d575be69a60000dd6f6269958cf75bd62d85637cd5758b6038df355d62d83e37cd5762698000375be69a65633dd6f
noncomputable def c472trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 390154829172055) c472trrrl c472trrrr
noncomputable def c472trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432822078135591) c472trrl c472trrr
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26008344194) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679072984554381) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x7d58c05638cf8c00e35637cf8df0e37e37d50005558cf0000c0000), (unpackWindows 16 3 6 0x9a69989a62d89962d89925984962d25801969a64989922d84962d24962c658b000180000), c472t⟩
theorem c472tllll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllll.values = true := by
  decide +kernel
theorem c472tlllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlllr.values = true := by
  decide +kernel
theorem c472tlll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432737500061528) c472tllll c472tlllr (by decide +kernel) c472tllll_closed c472tlllr_closed
theorem c472tllrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllrl.values = true := by
  decide +kernel
theorem c472tllrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllrr.values = true := by
  decide +kernel
theorem c472tllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432821056759412) c472tllrl c472tllrr (by decide +kernel) c472tllrl_closed c472tllrr_closed
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679114020382324) c472tlll c472tllr (by decide +kernel) c472tlll_closed c472tllr_closed
theorem c472tlrll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrll.values = true := by
  decide +kernel
theorem c472tlrlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrlr.values = true := by
  decide +kernel
theorem c472tlrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1446502425) c472tlrll c472tlrlr (by decide +kernel) c472tlrll_closed c472tlrlr_closed
theorem c472tlrrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrrl.values = true := by
  decide +kernel
theorem c472tlrrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrrr.values = true := by
  decide +kernel
theorem c472tlrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200166954551677) c472tlrrl c472tlrrr (by decide +kernel) c472tlrrl_closed c472tlrrr_closed
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111649121361993) c472tlrl c472tlrr (by decide +kernel) c472tlrl_closed c472tlrr_closed
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 322755353630860) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trlll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlll.values = true := by
  decide +kernel
theorem c472trllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trllr.values = true := by
  decide +kernel
theorem c472trll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679111639262117) c472trlll c472trllr (by decide +kernel) c472trlll_closed c472trllr_closed
theorem c472trlrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlrl.values = true := by
  decide +kernel
theorem c472trlrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlrr.values = true := by
  decide +kernel
theorem c472trlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427254760393598) c472trlrl c472trlrr (by decide +kernel) c472trlrl_closed c472trlrr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427256859642686) c472trll c472trlr (by decide +kernel) c472trll_closed c472trlr_closed
theorem c472trrll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrll.values = true := by
  decide +kernel
theorem c472trrlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrlr.values = true := by
  decide +kernel
theorem c472trrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679027186062978) c472trrll c472trrlr (by decide +kernel) c472trrll_closed c472trrlr_closed
theorem c472trrrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrrl.values = true := by
  decide +kernel
theorem c472trrrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrrr.values = true := by
  decide +kernel
theorem c472trrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 390154829172055) c472trrrl c472trrrr (by decide +kernel) c472trrrl_closed c472trrrr_closed
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432822078135591) c472trrl c472trrr (by decide +kernel) c472trrl_closed c472trrr_closed
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26008344194) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679072984554381) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 16675811297
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1663000030200003ac64640660003aa5318c0000c08cc4800375400000000600cc48000180000c01d62c00000003201
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625c000163c06600754c6000c3ac5928066000048e4b960000c080000064302000158c8c080030003612
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972195296002) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312e0198972ccc4b966598c63180030000), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972195296002) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 20515811297
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbce8640670003ba50000000c804ce4816d85c3392b5b61700000ef3a193392b5adb00ce4800b6c0339205adb0000300779b800000000600ce48000180000cb6de6e0ce4800385c
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c98016b5b77260b5ad6ddc98000058f000c3bcdd4800336f37527260002d6dc0030003712019c01dd3380005e74302019cb5b6e940000064302019c00012380672db74ce
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27650349989) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6dc03bb6f31de6b5b40b6ad6b02d6002c0018000), (unpackWindows 4 3 5 0x19c67240030000), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27650349989) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 21795811297
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x341205ad9240680003ca53412002d9240000f35b193412b5be59000000032010000fcd6c64d048003964000c01e6b000032df9ac0343605adec0000000018034120000600d0d800b7b03436b5adec0d04816f964
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8264b5ad6fe099000b5bf826405ad6fc0033f3585a01a0b7e53580030f3585a8264000163c0682d6cda6000c000e048068016cda600019ad8c08068016fced01a0b5bf3b4000006430201a0000123806800794d6
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894608782921) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7e403cbf351e6ab5bc0b7ad6b02d6002c0018000), (unpackWindows 4 3 5 0x1a068240030000), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894608782921) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23075811297
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32cc800385c3392000e1712cc800385c000c01de6e12ccde779b0cb3379de6c00035e779b8cb3201de6c0ce480779b04b3201de6c12cc800018000000000600ce48000180cb320000600ce4de779b0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19960ef3be56658000ef95c960ef3be5019d3bcee940670003ba5019c3bcee95c960003be500003bce8672cccef385c0000000c804ce4cef385c4b323bce1732cc8ef385c4b333bce1700004ef3a19
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 885986900060) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xce48eeb6424b32002d90b2cc800b642665979df2b99960077cae725979df2b8ce4800b642665800032b80030003712725800032b80005e7430266593bcef940000064302019c0001239c960077cae
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x726179dd73d9985e775cf726001dd73dc98000058f6660000163d99800775cf000c3bcdd4806700774ce019d79dd3392ccceeb642cb323bad908ce4ceeb642cb333bad9080034ef3752
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291861276226) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964493454309) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80779de63bcc0018000), (unpackWindows 8 3 5 0xcb329664067332c725867240030000), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 885986900060) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291861276226) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964493454309) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 16675811397
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c0c3330fcc0fc33f000c0c3033c0ff0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3fd000b00203f70fd0f073c13f043fd
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3c23f0803ec308cc2cc08f0203083c2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfc3feccf80fec3fb3fe
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 2595811497
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x618c0000c080000eb19190198000ea94c6300003023312000df512f5000020100000000600cc48000180000c01d62c00000003201
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x625e000143d8978004b2a019801d53180030eb164a019800012392fb00006127d980000c080000064302000158c8c080030003612
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076001891074) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 10 3 5 0x12fb312f7d980330cc4d986618c63180030000), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076001891074) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 3875811497
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1463000030200003ac64640660003aa5318c0000c08cc480037d400000000600cc48000180000c01d62c00000003201
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e000143c06600754c6000c3ac5928066000048e4bd40000c080000064302000158c8c080030003612
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2105339282178) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312f019897a8cc4bd46518c63180030000), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2105339282178) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 10275811497
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x377bbab8339a0077b21c9683bdea8725bdef7aa0003007bab8019ddeef291c968000ea800000000600ce48000180019c0eef291c96801dea8
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33920ef76d40007775b19019c000f694ce4801ddb53393def63b00000003201339bdef7b20ce480038ec33920ef63b00000f75b19
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886512017096) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67007b4d6019ddeed358ce4800a6c633920ea9b18ce4f7aa6c60001bad8c08067000048e3393def76d406777bddb500000190c080030003712
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7263def55dccecf7bd96f726200755ddc9883bd5777262000143ccec801d96f000dddd5d6806703b26e6019ddec9b98cec83bd96f
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821516122) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27652775349) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x77bd077a0077bdd807beeea3dd40018000), (unpackWindows 4 3 5 0x19c67240030000), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886512017096) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821516122) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27652775349) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15395811497
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf3cf00025f5c1922c045d3d5122cf00025f5c2cf3c00097d70f7e1000011100000000000c00648b000003002d58400004440000600375948
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb3d700000945000000003100400000dd65a1900648000374b4b54d0000040148b3c045d3df0b3cf01174f7c3cf3c045d3df0f7d700000401
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110548163286388) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb3df0001215e0064800002c3800060000d21248b54000484d800000031060248b5400117614b3df00045d853cf7c00117614000075968602
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3cf3c00115ddd22cf000457772cf3c00115ddcb3df000017270064800dd2d9800060dd6526a48b540000343cf3df00001727
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 268139103330654) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 268104743520581) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdd0dd6400110000c0000), (unpackWindows 10 3 6 0x3cf7cb3df48b5401923cf3cb3cf48b3c648b000180000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110548163286388) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 268139103330654) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 268104743520581) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 16675811497
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1663000030200003ac64640660003aa5318c0000c08cc480037d400000000600cc48000180000c01d62c00000003201
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x625e000163c06600754c6000c3ac5928066000048e4bd60000c080000064302000158c8c080030003612
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2109634249474) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac40018000), (unpackWindows 9 3 5 0x312f019897accc4bd66598c63180030000), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2109634249474) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 20515811497
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x670003ba53392000e370000000320100003bce86400300779b800000000600ce4800018033920065ad0ce4800b6c4
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x725a000339dc98800058f725a00032bc06700774ce000179d0c08067000048e000c000dc480030ef3752
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 4 3 5 0x19c67240030000), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 21795811497
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd9b6ae0ce4afb38b43393dece2d00032e6dab8019cbeb729006777adca400000000600ce48000180019c05b7290ce481738b4
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c05cdb94ce4817d6c53392bef5b14ce4f7bd6c500003dd6c640670003da53392000e3b00000003201000136d6c64ce4800b6c5
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805812920) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd36d5d680672e6d4d6019dd9b5358067007b4d60001bad8c08067000048e019ddecdb9400000643020000dad8c080030003712
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c98f7bdecf7262002fb3dc98817decf7262bef7b3ccecafbd9b77262000163ccec800b9b733b205f66dccecf7bd9b7
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821516122) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27698869989) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3bdeafbd02fa01ec7bacdb5ef66becc0b9f66d5cda002c0018000), (unpackWindows 4 3 5 0x19c67240030000), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805812920) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821516122) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27698869989) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 16675811597
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33b201df790ce580038dc775a000e373bd680038dc765a0001233b96800048c00000000600ce58000180ce5a000060000300779b8
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000dc480000064302000179d0c08067000058e019c000eeb5d9c8003bb5ef7201df790000000320100003bce867b9c8003bb5
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2052055334372) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c01c72bccee80776ee777a01ddbbbbde80776eeef72000db1806700775ceee720001a98cec80036c67772000db180030ef3752
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde8efbee7019c3befb9ccee8efbee7777a3befb9ddde8071cb7777200272dfbdc8009cb733ba01c72dfbde8071cb7
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 888118746295) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034874975910) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bcc0018000), (unpackWindows 11 3 5 0x1def5dde99ddef72eee7b9cbb3933b203380030000), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2052055334372) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 888118746295) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034874975910) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 99819297
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30200c0b0302003f703c130f0700fd3030400c1c03043030000c300300c03003c1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc003003fb00fe000fb03c230f0b003e3030800c2c0308cf0203c0b0f020fc0803c2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 163819297
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x302c0008c002c03f4c3c1003f4000200f0400c1c0304300c000c03030c000703c1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c003000fb03c230f0800fec03083f020030b0f0230c080f0233c0803c2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 227819297
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0b03020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe3000c003ec0f08c3c2003f800c2c0308cf0203c0b0f020fc0803c2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c489M : Machine 4 := unpackMachine4 291819297
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c080f0200c0800fdc03f70302c0f0700c100f04300c000c0303000304c3c1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300033000f00fe000f800fe0000c03c2c0f0800c233c083f02c0308c3c2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 419819297
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3000c03c203c0800c2000f803c1003f4300c000c03030003040302
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 483819297
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8c00300f080f0200308003e003f400c100f04300c000c030300c0040302
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 547819297
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3023000830020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c003000fb03c230f0800fec03083f020030b0f0230c080f0233c0803c2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 867819297
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3023000b30020000800fdc03f70002c0f0700c100f04300c000c0303000304c3c1
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033003fb00fe30f0803c2c0f08003e003083f02cfc0b0f0230c080f0233c0b00c2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 931819297
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cf30333c0cc00fe00f08003e300cc0f02003f403020030400300c0c0300c00f0400c2
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 163819497
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf002c000bc002c03f7c3c1003f4000200f0400c1c0304303c000c03030f000703c1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf003003fb00fef0f0803c2c0f08003e0030bcf023fc080f02c0c0bc302c3c0b00c2
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 227819497
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000803020000800fdc03f70002c0f0700c100f04303c000c0303000307c3c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8f003000fb03c2f0f0800fec0308ff020030b0f02f0c080f02f3c0803c2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 291819497
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c080f0200c0800fdc03f70302c0f0700c100f04303c000c0303000307c3c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000cf0030000c00fec03fb0003f0f0803c2c0f0800c2f3c08ff02c0308003e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 419819497
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c03c203c0800c2000f803c1003f4303c000c03030003040302
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 483819497
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f8f00300f080f0200308003e003f403c10c0f4303c000c03030003040302
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 867819497
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x302f000bf0020000800fdc03f70002c0f0700c100f04303c000c0303000307c3c1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033003fb00fef0f0803c2c0f08003e00308ff02ffc0b0f02f0c080f02f3c0b00c2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 931819497
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000f800c200f0800fe00c0803c1003f4303c000c03030003040f02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1187819497
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3020030403c1003f4f03c000c030300c0f3f03c
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c3fbf0fe3c0cc00fe0030803c2000f830fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 99827297
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 163827297
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c080fdc3f400200040c100c0c3030330c1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 227827297
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fd000830203070c100c0c3030300fd
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 291827297
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303fb0fe000cfc2c3083c2cf0803e
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 419827297
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0c20f0803e03040fd00c0c303030302
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 483827297
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00303083c200f80c103f4c0c00c0c303004302
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 547827297
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b0fd000b00203070c100c0c3030300fd
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 739827297
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203f70fd0c080c100c0c3030330c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb3c2030b0c20f08fc2
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 803827297
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f430230040c100c0c3030330c1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2030b0c20f0803e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 867827297
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc020c0b0fd000b00203070c100c0c3030300fd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03e03fb0fe0f0b3c23c080c2c308fc2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 931827297
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fec3fb0333f0bfc2c3083c2cf0803e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1187827297
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2c308cc20f0803e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 163827497
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b002c3f400230080c1c304c3c00c0c30c0040fd
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fbc03ff0803e03f83c2cf080c23c0bf02c308fc2
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 227827497
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c3030f00fd
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef00ffc200f80fe0f0b3c2fc080c2c308fc2
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 291827497
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0b0fd0c0b30203070c100c0c3030f00fd
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00c0fec3f80033f0bfc2c3083c2cf0803e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 419827497
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00c0c20f0803e03040fd00c0c3030f0302
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 483827497
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0303083c200f8c3d03f4c3c00c0c300304302
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 867827497
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c103f4c3c00c0c3003070fd
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0cffc200f80fe0f0b3c2fc080c2c308fc2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 931827497
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0cc0c20f0803e03040fd00c0c3030f0302
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1187827497
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303f83c200f8cfe0c080c103f4c3c00c0c30f0f00c2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 99835237
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c302030803e03300c100c0c3000300fd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 99835257
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303080020c0803e00f4001030400c00c0c3003300fd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 99835277
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c080c200f80c100c0c3003300fd
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 99835597
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c080c200f80c100c0c3003f00fd
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 163835217
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c200f80fd00c0c300304302
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 227835237
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4fcc33303cccf300c1
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3083c2cf08f02cff4302cc080c2
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 227835257
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080fdc3f4002c0040c100c0c3030330c1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0fe0f0f3c3c30803ecc08f0203080fe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 227835277
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0fd000b00203070c100c0c3030300fd
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c3f83c3cf0c03e3c080c2c3080fe
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 227835297
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0fd000830203070c100c0c3030300fd
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c00c3c3cf0c0fe030b0c200fb0fe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 227835477
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0fd000b00203070c100c0c3030f00fd
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3c30803e3c0bf0203080fe
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 227835497
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c3030f00fd
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc030f0f3c300f80fefc080c2c30b0fe
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 2851835217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf030c0c200f83c3000803d03f400100c0c300304302
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4131835217
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0fd00c0c300304302
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5411835217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e000c3c303f430200c0c3003040c2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7971835217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f403fd0ffc000c10330430f00f3c00330000c0303003cc033f0
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03f0c00cf0333c033e03cf80cc200c0800c2000f803c3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 9251835217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c030200308003e0030400fd000c0303000c040c02
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 10531835217
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e0f0c0fd00c0c300304302
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 11811835217
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c3000c3030f0c30203080c100c0c3003f403e
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 15651835217
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0c200f83c330f40fd00c0c300304302
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 18211835217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308302cc08f02c3040fd00c0c3003070fd
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc3ff0cc3ff00c3c300f8003c00f3c3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 24611835217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030803e0f0c0fd00c0c300304302
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 419835217
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c0f3e00f0c0cc200c0800c2000f800fd003040cc10cfc000300c0c00f300ffc00ffd
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 483835237
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0c003300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1cf30ccc0f300cccc30f0cc330fcc
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c545tll c545tlr
noncomputable def c545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2cc08f023008002c0083020ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c303f833eccf803e0f0b3c2c0f83fe
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trl.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trr.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 483835257
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30010c04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff733d03f70fdcf0703d3c040c1c30433d
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c20c0b302000b0023008f02
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c30ff80c3c0f833e03fb0c3
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 483835277
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083fdcff4002ccf40fd03070c10cf70fd
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfb3c200fb03e030b0c20c0b3023c083c2
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 483835297
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c00fe3000c03c203c0800c2000f80c020030400fd0c00400300c0c0300c03c040302
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 483835477
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e9300003020198000eab4c630000302498c0000c08000000320100000000600cc58000180659e00012300000eb2819
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc01d64cc0660075b4a332c000df58003000361200000190c080005650302019800016380030eb2642
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089289446146) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3ac80018000), (unpackWindows 9 3 5 0x1996659e0332cf4bd26498c63180030000), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089289446146) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 547835237
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c13304fcc33303cccf300c1
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080c2c30b3020ff73fd0c08f02
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe00f833eccf83fe
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 547835257
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ccc3f30ff000c0c3033c0c0c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd000b0fdc30703d03f43fd
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c551tll c551tlr
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3feccf80fe330c03e0f0b3c20308302cc08f02c30833e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 547835277
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08002c0083fd03f70fdcff40c13330fcc3fc003030c0cf030330c1
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe03fb0fecff833e00fb03e0f08f02030b0c2cf0b33e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 547835297
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf02c0c08c3020c00b0002300080302c03f700c1003f4300c000c03030003040002
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0cc3c33000c00fec03f803c330f0803c2c0f0800c233c083f02c0308003e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 547835477
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0bc3023c00b0002f00080302c03f700c1003f4303c000c03030003040002
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0fc3c3c03f8003e003f803c3c0f0b00c200f08ff02c3c0bcf020030bc3c2
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 611835217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff400c1003f40cfd0fcc033f0000c030300f0c03ff0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0c0303c0c03c3030f80f3e003080cc2000f80003
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 739835237
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0c23c0bf02030803e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 739835257
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c02c3f703d03f40020307cccc007c0c00c0c3033330c1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc0c2c308f020c0b302fc0803e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 739835277
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080fdc3f4302f3300c100c0c3033330c1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03efc080c2c30b03e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 3363835217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c200f83f303f4cfd00c0c300304302
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 5923835217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcc03e00cc00f0c080fd33f4c0100c0c3003040c2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 8483835217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfd0cff40cc1003f430fd0cfc03ff0000c0303003cc000c1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03f303fcc03cf03308003e0fff40302003080f3e
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 12323835217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff43fc1003f430fd0ffc000c1000c030300cfc033c1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03f303fcc03cf000f80f3e0fff40302003080f33
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 16163835217
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0c200f83f303f4cfd00c0c300304302
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 18723835217
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308cfdf3f4302f0040c100c0c30f0c00fd
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f30fbc3ef0cccff
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 25123835217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff00fcc00c2000f80ff30fff430fd0cff400c1000c03030003f40302
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 867835257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c3f4002c0080c1c307c0c00c0c30c0040fd
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3f83f3cfcf0c200fbf02cc08f020308cfe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 867835277
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0fd000b00203070c100c0c30f0300fd
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cfefc080c2c30bcfe
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 867835297
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002300b0c103f7c0c00c0c3003070fd
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f300f8cfefc080c2c30bcfe
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 867835337
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f30c080c200fbc0c030400c00c0c3030300fd
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 867835477
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0fd000b00203070c100c0c30f0f00fd
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcfe0fcf3f3c30803e3c0bf020308cfe
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 867835497
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c103f7c3c00c0c3003070fd
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc330fcf3f300f8cfefc080c2c30bcfe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 867835537
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc0fe33f83fe03083c20f040fd0c0803e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 867835577
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0c200f8cfe03040fd00c0c30f0f0302
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3491835217
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b3023008002c00bc0203f70c1c0f700100c0c3003070fd
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff3cfccff3f03ccf3f3cf0c2fc080c200f83f3
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 4771835217
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3040fd00c0c3003070fd
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c30803ec0fb3f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 6051835217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308302cc08f02c3040fd00c0c3003070fd
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcf00ff0cc3f300f803330cf3f3
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 9891835217
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc03330000c030300f0c03f30
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff40cfd00ff40f3d000f40c3d00cf400fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303cf800f3033cc0c3e003080cc2000f8033e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c3f0f0c03c3c0f0cc3c30cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11171835217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd0030400fd00ff433f0000c030300c3c03ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf03fcc30cf0cf3c0f3e00308003e00cf803f3
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 12451835217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc003e000cc3033003f40302000c030300030400c2
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00ffc03c030f00fcc000f030cc33333c3cc300f
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 16291835217
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0c200f83f3f0f40fd00c0c300304302
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18851835217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc03ef0cc3f303f430200c0c3003040c2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22691835217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fcc003e00fcc30ff00c0803fd03ff400c1000c03030003f400c2
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25251835217
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffc0ff30c3fc33ff000f803020030800c1000c03030003f403f3
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1059835237
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0003300c33c03f000c303030c33f0
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133073ccc330ccc0f30fcc
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b3023c080c20ff73fd3f040fdc3f4302
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ff83f3cfcf33ecf0803e0cf80fe
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1059835257
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0c33303cc0fc33f000c0c3033c0ff0
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3f0703d03f43c1c0040c1c3073c1
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08f02030b0c23008302cff4002c00b302
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0fe00f833eccf83fe
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1059835277
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0c33303cc0fc33f000c0c3033c0ff0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff73c103070c10f04fc1
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3083c2cf08f02c008302cc080c2
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fe0cfb33e03f83fe
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1059835477
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x498c0000c0800056712010198000eab4c63000030200003ace260cc58075bcc00000000600cc580001805dde00012300000003201
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x300759b3000d59c58480660eb35c662ee000df58066000058ebbd20000c08000006430200013890c080030003612
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2101044314882) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x751d6759c40018000), (unpackWindows 10 3 5 0x18bbaeef0198662eef4bd26498c63180030000), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2101044314882) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1123835237
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04fcc33303cccf300c1
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc08f02030b3fd03f70fd0ff4302
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ff83f3cfcf33ecf0803e0cf80fe
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1123835257
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13330fccc004ff000c0c3033c0c0c
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d0f073c13f040fd
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2030b0c20f0b302c008c020c08f02
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fe0cfb33e03f8cf3
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1123835277
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13330fcc0304ff000c0c3033c0c0c
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd000b0fdcf04fc103f43fd
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3c200fb0c2cc08f0203083c2
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3feccf80fec3fb3fe
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1187835237
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc003300c3030cf000c303030c0ff0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4fcc33303cccf300c1
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3083c2cf08f02cff4302cc080c2
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fe0cfb33e03f83fe
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1187835257
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0b002300b3fd03f70fd000b0c1c0040c1333003030c0c0c3f3303d
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8cf300fb3c23f0b0c23c080c20f080fe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1187835277
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02c00b0fd0008302c304fcc0304c0c00c0c3033300fd
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf3fec3f83fe0fcc03ec0fb3c2c3083c23f080fe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1251835217
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300308003e00fcc00fd000c03030003040302
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 38883217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30803e03040303004302
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 109283237
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f33e300c03e030b0c20cfb30233043020304030c0c300cc304f02
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 109283257
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304cc1000800100c3030c0300c1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 109283277
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cc100080c100c3030c0330c1
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e300c03e3c080c2c30833e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 109283297
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08cc10c080c100c3030c0330c1
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c003300c33e030b0c200fb33e
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 109291337
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300f8302030833e330700c0304c3000c303000300cd
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 109299337
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33e300c0c2000830200f800d0304cc1c030030c0c0c3000040cd
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 109307337
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c03e0c080c20cf80c13304c3000c3030c0300cd
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 109331337
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0033030cc0cc30000c0c0300c0c03c30
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc304cccc00304c30c333c0c00c33030c0cc
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf800c2033080ccd0f30433c1003340302
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30f30c3c0300cf80f3e0c00c3303
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 109339337
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c300cf83003003080c0200c08003e0c3040301003043030000c0c0303003000cd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 109347337
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c03e0c080c20cf80c13304c3000c3030c0300cd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 109371337
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cf8c0303080fd0c0803e030700c3030c3000c30300030cc1
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 109379337
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d3307cc1f0f700cf004c3000c3030f0c00c1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00fc3e0cf803e0c080c230f8f3e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 109387337
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc03f0f833e030803e30f8f3e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 109435337
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f000cc0c3300ccc0cc30000c0c0300c0c03c30
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c103330cccc0030400cc30030cc0c30c30c0cc
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e003080cc2000f80cfd0f30433c1003f40302
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c3cc300f0c330303cf830030f00c30c3
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 109283357
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3030803e0cf80c1330700c00c30303004302
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 109283377
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023304002c0080c100c3030c0330c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 109283397
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0c200f833e0304cc100c3030c030302
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 109291437
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c133040cd00f303c00c303030c00c1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 109299437
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c1330400dc0f000100c303030c00c1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c03e0cfb33e3c080c2c008302cc0b0c2
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 109307437
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc1033703c00c303030c00c1
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 109331437
noncomputable def c616tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc030f0cccc00f300fcc3f03000cc33030000c0c0303c0c03330
noncomputable def c616tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc033f0ccfc0f3f0cf3c0fcf03c3c3f0f00f3c3fcf0
noncomputable def c616tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c616tlll c616tllr
noncomputable def c616tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333c3ccf0033c30cf0333ccc0f0f03c3ffc3fff0300f3f03c
noncomputable def c616tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc333f0c0fccc3f0f0fccfcf0ff3c03cf0cf3c0fcf3ff3c
noncomputable def c616tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c616tlrl c616tlrr
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c616tll c616tlr
noncomputable def c616trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc00304cffccfff0fffcccff0f3fc3f3f3fcfc30ff3f3fc
noncomputable def c616trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd30f37f0cd03334cccd0c33730cdcc3040cc130334f0cd
noncomputable def c616trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c616trll c616trlr
noncomputable def c616trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3020030b3fcd3ff37ffcd03f34cfcdccf34f3cdfcf343fcd
noncomputable def c616trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30ff0f30c30f30f3cc303cf83003000f8033e30cf830c3
noncomputable def c616trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c616trrl c616trrr
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c616t⟩
theorem c616tlll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlll.values = true := by
  decide +kernel
theorem c616tllr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tllr.values = true := by
  decide +kernel
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c616tlll c616tllr (by decide +kernel) c616tlll_closed c616tllr_closed
theorem c616tlrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrl.values = true := by
  decide +kernel
theorem c616tlrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrr.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c616tlrl c616tlrr (by decide +kernel) c616tlrl_closed c616tlrr_closed
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trll.values = true := by
  decide +kernel
theorem c616trlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trlr.values = true := by
  decide +kernel
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c616trll c616trlr (by decide +kernel) c616trll_closed c616trlr_closed
theorem c616trrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrl.values = true := by
  decide +kernel
theorem c616trrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrr.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c616trrl c616trrr (by decide +kernel) c616trrl_closed c616trrr_closed
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c617M : Machine 4 := unpackMachine4 109339437
noncomputable def c617tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85e4000eae16b5806eab892d6000eae2179000058c5ad6000eae2f258003ab892d60001632f2580001805ad600016316b58000180000000006020d4000018092d60000602f25800058c
noncomputable def c617tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b5d5ceab8bc97573aae217939ceab892d6e73aae2f25b9ceab85ad7573aae2f258dceab885e4373aae16b58dceab8bc9601baae2179006eab892d6373aae16b5b9ceab8
noncomputable def c617tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522622651064) c617tllll c617tlllr
noncomputable def c617tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ad601d6ae24b58075ab8bc975abaae16b5d6aeab892d75abaae217956aeab8bc96eabaae16b5baaeab892d6eabaae2f258eaeab85ad63abaae24b58eaeab885e43abaae21793aaeab8
noncomputable def c617tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f25d5d5ab885e55756ae16b5d5d5ab8bc96e756ae217939d5ab892d75756ae21790dd5ab85ad6e756ae24b58dd5ab885e401d6ae16b58dd5ab8bc963756ae24b5b9d5ab8
noncomputable def c617tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239882218168) c617tllrl c617tllrr
noncomputable def c617tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300313397944) c617tlll c617tllr
noncomputable def c617tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92d6000d752f2580035d485e55ad6ae24b5d6b5ab8bc975ad6ae16b580035d485e4ead6ae24b5bab5ab8bc96ead6ae21790eb5ab892d63ad6ae2f258eb5ab85ad6ead6ae16b5d6b5ab8
noncomputable def c617tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x217939ce5d45ad757397524b5b9ce5d485e437397516b5b9ce5d4bc96e7397516b58dce5d492d63739752f25806e5d45ad601b97524b5806e5d485e401b9752f258dce5d4
noncomputable def c617tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300223436244) c617tlrll c617tlrlr
noncomputable def c617tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc975ab975217956ae5d45ad75ab9752f25baae5d485e4eab97524b5d6ae5d45ad6eab9752f258eae5d485e43ab97516b58eae5d4bc97573975217955ce5d492d63ab97524b5baae5d4
noncomputable def c617tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5d5d55d492d75755752f25b9d55d45ad6e7557524b5b9d55d485e4e7557524b58dd55d4bc96375575217900755d492d601d5752f2580755d45ad637557521790dd55d4
noncomputable def c617tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560550004180) c617tlrrl c617tlrrr
noncomputable def c617tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522712171988) c617tlrl c617tlrr
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564947640) c617tll c617tlr
noncomputable def c617trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85e55ad5750000000320192d75ad57521793ab55d45ad75ad5752f25d6b55d492d6ead57521790eb55d45ad6ead57524b58eb55d485e557557516b58eb55d4bc963ad5752f25bab55d4
noncomputable def c617trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21790dce72d5ad6e739cb64b58dce72d85e401b9cb56b58dce72dbc963739cb56b5806e72d92d601b9cb6f25800372d5ad6000dcb64b5800372d85e4000dcb6f25806e72d
noncomputable def c617trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895098043425) c617trlll c617trllr
noncomputable def c617trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc96eab9cb61793aae72d5ad6eab9cb6f258eae72d85e43ab9cb64b5baae72d5ad63ab9cb6f25d5ce72d85e55739cb56b5d5ce72dbc96e739cb617939ce72d92d75739cb64b58eae72d
noncomputable def c617trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b5b9d572d92d6e755cb6f258dd572d5ad63755cb64b58dd572d85e43755cb64b5807572dbc9601d5cb617956ae72d92d75ab9cb6f25d6ae72d5ad601d5cb6179007572d
noncomputable def c617trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560640415533) c617trlrl c617trlrr
noncomputable def c617trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522682812205) c617trll c617trlr
noncomputable def c617trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85e4ead5cb56b5d6b572d92d6ead5cb61790eb572d5ad6ead5cb6f25bab572d92d63ad5cb617955d572d5ad63ad5cb64b5d5d572d85e4e755cb56b5d5d572dbc975755cb6f258eb572d
noncomputable def c617trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd0bb9d5c49342f5757124d0b8075c49342eeabb124d0bd6aec49342e3757124d0bb9cec49342f573b124d0b806ec49bc975ad5cb617956b572d342e373b124d0b8eaec49
noncomputable def c617trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522713118509) c617trrll c617trrlr
noncomputable def c617trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x341a000100cd0b800396301a0eae2f7806855d8bde01a03ae2f7806856b8bde01a03762f78003000381201a001e2ed80000064302342eead7124d0bd6b5c4901a00001a3806839d8bde
noncomputable def c617trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd0bbab5963342f5ad658cd0bd5d5963342e375658cd0bb9d5963342e3ad658cd0bbaae963342f5aba58cd0bd5ce963342e373a58cd0bb9ce963342e3aba58cd0b8075963
noncomputable def c617trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896440658275) c617trrrl c617trrrr
noncomputable def c617trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896455629897) c617trrl c617trrr
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239942379309) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239971739092) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6aead475ad5d573aa375403ad6ae755c3abaae739ce1b9c01b80018000), (unpackWindows 9 3 5 0x1a1785e40340d06de4b92d6b5ac0030000), c617t⟩
theorem c617tllll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllll.values = true := by
  decide +kernel
theorem c617tlllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlllr.values = true := by
  decide +kernel
theorem c617tlll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522622651064) c617tllll c617tlllr (by decide +kernel) c617tllll_closed c617tlllr_closed
theorem c617tllrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllrl.values = true := by
  decide +kernel
theorem c617tllrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllrr.values = true := by
  decide +kernel
theorem c617tllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239882218168) c617tllrl c617tllrr (by decide +kernel) c617tllrl_closed c617tllrr_closed
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300313397944) c617tlll c617tllr (by decide +kernel) c617tlll_closed c617tllr_closed
theorem c617tlrll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrll.values = true := by
  decide +kernel
theorem c617tlrlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrlr.values = true := by
  decide +kernel
theorem c617tlrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300223436244) c617tlrll c617tlrlr (by decide +kernel) c617tlrll_closed c617tlrlr_closed
theorem c617tlrrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrrl.values = true := by
  decide +kernel
theorem c617tlrrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrrr.values = true := by
  decide +kernel
theorem c617tlrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560550004180) c617tlrrl c617tlrrr (by decide +kernel) c617tlrrl_closed c617tlrrr_closed
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522712171988) c617tlrl c617tlrr (by decide +kernel) c617tlrl_closed c617tlrr_closed
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564947640) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trlll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlll.values = true := by
  decide +kernel
theorem c617trllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trllr.values = true := by
  decide +kernel
theorem c617trll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895098043425) c617trlll c617trllr (by decide +kernel) c617trlll_closed c617trllr_closed
theorem c617trlrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlrl.values = true := by
  decide +kernel
theorem c617trlrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlrr.values = true := by
  decide +kernel
theorem c617trlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560640415533) c617trlrl c617trlrr (by decide +kernel) c617trlrl_closed c617trlrr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522682812205) c617trll c617trlr (by decide +kernel) c617trll_closed c617trlr_closed
theorem c617trrll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrll.values = true := by
  decide +kernel
theorem c617trrlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrlr.values = true := by
  decide +kernel
theorem c617trrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522713118509) c617trrll c617trrlr (by decide +kernel) c617trrll_closed c617trrlr_closed
theorem c617trrrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrrl.values = true := by
  decide +kernel
theorem c617trrrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrrr.values = true := by
  decide +kernel
theorem c617trrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896440658275) c617trrrl c617trrrr (by decide +kernel) c617trrrl_closed c617trrrr_closed
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896455629897) c617trrl c617trrr (by decide +kernel) c617trrl_closed c617trrr_closed
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239942379309) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239971739092) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 109347437
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc1033703c00c303030c00c1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 109371437
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3070c133040fdf0f303c30f0c3000c3030f0c00c1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c0300f80c2c308f020c0b302fc0833e
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 109379437
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b30203f7cc130f70fdc307c010304c3000c3030c0f0cc1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cf3efcfbc030cf8c3ef0fb0c2fc080c200fb33e
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 109387437
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0b0fdf3040fd0c080c1c304c3000c3030c0f0cc1
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3fcf8c03f00c33eccf803e030b0c230f8f3e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 109419437
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a000eaf2179006fabcbcaa000eaf2b5a800058c85e4000eaf255a8003abcbcaa0001632b55800018085e40001632f258000180000000006020d400001809556000060255a800058c
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd068003c2185e4000deb6b5abdefabcbcaaf7beaf255abdefabc0000000c80655a8defabcad6a37beaf21790defabc956a01beaf2b5a806fabcbcaa37beaf21793defabc
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241224370876) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a37bdf561793def7d5bcaa37bdf56b5a806f7d585e437bdf5655a8def7d5bcaa01bdf54d0bbdefc4985e401bdf54d0b806fc49956a000deb6b5a80037ad342e37bf12655a806f7d5
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd0b8def963342ef7be58cd0b800396301a0f7e2f78d068000403342e01be58c003000381201a001e2ed80000064302956af7bdf56b5abdef7d501a00001a380680df8bde
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241288857557) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3241223927725) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def1bde01bc0018000), (unpackWindows 9 3 5 0x1a17ad6b2ad6f2ac2f201a068340030000), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241224370876) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241288857557) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3241223927725) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 109283457
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c304cc10c08c0100c3030c0f00c1
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e300f03e030b0c200f833e
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 109283477
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023304002c0080c100c3030c0f30c1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e300f0c2cc08f02030803e
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 109283497
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f33e300c03e030b0c20cfb30233043020304030c0c303cc304f02
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 109299537
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1330703c00c303033c0001
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33e300c0c20f340020c0803e
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 109331537
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff000c1333f0cf3c303f0c3fc0ffc03cf00cfc00f30000c0c0300c3c0c03c
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30c30c0f3e0c00c3cc3000f800c2033080fcd0330403cd00c08033e
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 109379537
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d3307cc133f703cf004cf000c3030f3c00c1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc033cfbf3ef00cc3ef0f80c2fff430200f833e
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 109283557
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0c200f833e0304cc100c3030c0f0302
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 109283577
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023304302cc080c100c3030c0f30c1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f33e300f03ec308cc200f833e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 109283597
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330c0c200f833e0304cc100c3030c0f0302
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 173283217
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c03030b3023c0b0c23008002c0080c100c3001c304302
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 237283217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c033c080c2c30b0020c0b0c100c00c1000b302
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 301283217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03c30803e000f3023c0b0c100c00c10c080c2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 429283237
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e03040300030302
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 429283257
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c000c0004002
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 429283277
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f800200c000c0304302
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 429283297
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e000c30200c000c03040c2
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 429283337
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e03040300030302
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 429283357
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c000c0004002
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 429283377
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f800200c000c0304302
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 429283397
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e000c30200c000c03040c2
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 429291437
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 429299437
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c03000830203080c1003403c00c0c3000040cd
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 429307437
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 429331437
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103304033c0ffc0003c03cf030f00f3c00330000c0303003cc033f0
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c30c303cf830030f30c0cc2000f8030200f340fcd00308033e
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 429339437
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c00c0c0200c0800c200c0400c1000c03030000f000cd
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 429347437
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 429355437
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00fcc030f00f3c03c30000c03030030c03330
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400cd033340f3c000f00c3c00cf000c1
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c033e03cf8003e00c0800c2033080c3e
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3cc30cf0c3f0300c0c330303c0c30c3
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 429371437
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c030c08cfdf3f40c20304c3cf0f3c3000c0c3000f00fd
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 429379437
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c010304c3d00f0c3c00c0c30f0c3c3c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c0c233f7cfd0c0803e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 429387437
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3c030403c00c0c30f0c0c3c
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef3f43020308c3e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 429435437
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f40f3c003040cc10cfc03ff0000c0303003cc0003c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c03c30cf0c0fc3000f80f3e00c0800c2033083003
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 429283457
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f80c100c003c3004302
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 429283477
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803e3c08302cc080c2c00b0c1000b03c00c003c0304c02
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 429283497
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e030403000f0302
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1709283537
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3397bdef8c4ce5801be3133960def8c400022f3a19019dbdc2f90000000320100010bce865cb66f7bdc072d8006f701cb6037bdc0000c045e6e0000000018072d800036800670008bac000db85e6e00670370be4
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x33b3bdee1cccec801b87333b20dee1ccce5837065f3396000100cce5800865f3397bdc197c00322f3752019c045d7380676e175ce019c0df32b80005e74302019c00016380030003712019dbdf32b800342f3752
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef60dec00dee17022f0bcd179ef7006e000200018000), (unpackWindows 4 3 5 0x19c672c0030000), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 2989283537
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc3cf0ccf0000f3003c303c00cf0000c000f0c03c30cf0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300200c080002c0008c002c0f04c3c10030700c100f0433c1
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c2c0f0b00c20330b0cc233c083f0230c080f02c3c0800c2
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0fc3f0cfe0c00c33c3003fb00fe000f80f3ec3cf80cfe
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 4269283537
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc3cf0ccf0000f3003c303c00cf0000c000f0c03c30cf0
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c0b000230008030230f0433c1c030403c1c0f040002
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c230f080cc2c330803c20fc0800c203c0b0f0233c0b00c2
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c30030cf0c300fc03f80cfe03cfb0f3e003fb0cfe
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 17069283537
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16db0000302318c0000c0ac6300003026d8c0000c080000003201000000006000670008aac000c04562e000022b1919
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33960021b5c00322b174a3396000100dcb68000b22000158c8c08067000058e000c000dc4806701155c6
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115456200200018000), (unpackWindows 9 3 5 0x2db6019ce5b4ce5b6c6b18c63180030000), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 18349283537
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3fe300c03e03083c203fbc03
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 429283557
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e030403000f0302
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 429283577
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e030403000f0302
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 429283597
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330cc0300f833e3c0c0c10c0803c00c03300cf00c2
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 493291217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e00340300304302
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 493299217
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f800d00c00010304002
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 493307217
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f800200c00c10034302
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 493315217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0c200f8003003400200c00010304302
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 493331217
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e00340300304302
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 493339217
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f800d00c00010304002
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 493347217
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f800200c00c10034302
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 493355217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0c200f8003003400200c00010304302
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 493371237
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f70c1330703d333300c3030c3000c303033c00c1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33ec30803eccfb3023c0b3fdc3f43fd0c080c2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 493371257
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0040c100c0c3030330c1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03030b0c200fb302c008c020c08f02
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 493371277
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200f8f02c008302cc080c2
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 493371297
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030c080c200f80c100f4c0c00c0c3030040fd
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 493371337
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c0fd0c080c230300c100c0c30003003d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 493371357
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e030403d00c0c3030300fd
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 493371377
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e030403d00c0c3030300fd
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 493371437
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c030c08cfdf3f40c200f7c3c0307c3000c0c3030f00fd
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 493371457
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40c100f4c3d30f3c3c00c0c30f0c3c01
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c0c233f7cfd0c0803e
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 493371477
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fd03070c100c0c3030f003d
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03030b0c200f8f02f008302cc0bf02
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 493371497
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c100f4c3c00c0c30f0c3c3c
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c03e300c30203f4cfdf3f40c2
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 493371557
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c302030803e030403d00c0c3030f00fd
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 493379217
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0c200f803d00c0c010304302
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 493387217
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803e3c08302cc080c2c00b03d000b0c100c00c100f4c02
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 493395217
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e00f40300304302
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1773411217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x199bdbaf94cc5ef7be4101980dbaf94cc5801be410000ebce8640660008bad33160def904000000320162e00def6e18b86f7bdb8000db75e6c0000000018062e0000368000301179b062e0006f6e000022f3a19
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3333bdeddccccc801b77333320deddcccc5836e85f3316000100ccc5800885f3317bdba17c00322f36520198045d7380666dd75ce01980df32b80005e743020198000163800300036120199bdf32b80033af3652
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef60dec00dedd7022eebcd179ef6e06dc00200018000), (unpackWindows 4 3 5 0x198662c0030000), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3053411217
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff0c00730133c03f000c00f0c3c33f0
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0fd0ff73fdc0f433dcf04fc100f733d
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83c2cf0803e3c080c23008302cc0b0c2
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc303f83fe300cfc3
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 4333411217
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ff003070c133c03f000c00f0c3c33f0
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b3fd000b0020cf733d3f0403dc0f43fd
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33e0f0b3c23c080c2c30803e
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc30ffb3fe300cfc3
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 5613411217
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c30730130043013c04001cfc0ff033c003003c30f00fc3001
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c23c080c20c0b002300b302cff733d0ff703d3f0403d0cf4002
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c33c0c0c30c0f003300f3030ffb33e03fb03ecf0803e0cf8003
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cf0f033cccf0c3f00f303cfc30f0f3c3003f30f
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 17133411217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fb0000302318c0000c0ac6300003027d8c0000c0800022b19190000000060000301158b00000000c8040660008aad
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33160021f5c00322b164a3316000100d8b78000b22000158c8c08066000058e000c000d84806601155c6
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115456200200018000), (unpackWindows 9 3 5 0x2df662de0330cc5bec6b18c63180030000), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 493419217
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e00f40300304302
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 493427217
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03030803e00f40300304302
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 493435217
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c03e0cf8f030c0833d00080c100c030100f40c2
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 557283217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c030c0803003040c2
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 1901283217
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f8c030c0803003040c2
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 3181283217
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e300c00200c00010304302
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 8301283217
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f8c030c0803003040c2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 9581283217
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e300c00200c00010304302
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 14701299217
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0c080c200f800d033400100c0c300304002
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 14701307217
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 14701315217
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 14701331217
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd03f340cc10ffc000c10033430f00f3c00330000c0303003cc033f0
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc3fc30f30c33c3000fc0f3e0c00c003e003080cc200cf830c3
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 14701339217
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fc030200308003e0030400cd000c0303000c040c02
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 14701347217
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 14701355217
noncomputable def c707tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c3c03cf00cfc03330000c030300f0c03f30
noncomputable def c707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf800c2033080fcd003340ccd00f340302
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c707tll c707tlr
noncomputable def c707trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030f00c03030cc0c300300cf80f3e0000c0c03
noncomputable def c707trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0c3f00cfc3fc30c30c3cc30cf0c003f
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c707t⟩
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tll.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tlr.values = true := by
  decide +kernel
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707trl.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707trr.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 14701379217
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0040c100c0c30f0c0c3d
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00c03f30ffc3e030803e30f8c03
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 14701387217
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cfdf3f40c100c0c30f0c00fd
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0300f8c3ef0fbc03
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 14701395217
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300c0c200f803ff3f40fd33f7c3000c0c300304302
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14701435217
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3308003e00c080cfd03ff400c20030433f00ffc03c30000c030300fcc000fd
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc0f3f0ff0c33c303f0c003f0fc0c3c0303c0c300303cf800030300c03c3
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15981283217
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e300c30200c0c0103040c2
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 21101283477
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0f0803e0c080c10f040c23ff3cfc0ff00fc00c00f033f3ffc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc03f30fccff300cffefffbcfe03f8cfe0ffbc03
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 22381283217
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00f8c030c0803003040c2
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 749291237
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc0c2cc08f02c30b0c1333700c00c3c300304302
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 749291257
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b3020308002c304ccd0004030f0c300c0307002
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 749291277
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33030b3023c0b0c2000b0c1333700c00c3c300304302
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 749291297
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033400c00c0c30f0c300c
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03e00cc0c20c0b3023c0b0c2
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 749291337
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c333334302030b00c0307c3000c0c3000300cd
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 749291357
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e30040c100c3c30c030ccd
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 749291377
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b302030b00233340020304030f0c300cc304c02
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 749291397
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c30c030ccd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 749291437
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30403c00c0c30f0c303c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200f8f023334302cc080c2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 749291457
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300fb03e030b3023c0b0c233340c1c30703c00c3c303004302
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 749291477
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b302030b00233340020304030f0c303cc304c02
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 749291497
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc0c2cc08f02c30b0c1333703c00c3c300304302
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 749291557
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc03e0c080c20cf80c1330703c00c3c30f0f0ccd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 749291577
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300fb03ec308f020308cc20c0b0c1333703c00c3c300307302
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 749299217
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b3020308002c034ccd0304030f0c0001c307002
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 749307217
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf0c23c080c200f8ccd0c080c100c3c30c307302
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 2029315217
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c03f0c23c080c200f8ccd0c080c100c3c30c307302
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 3309315217
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c03e30cc0c2cc08f02c30b00233340020304030f0c0001c304302
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4589315217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf00fc308f02030803e0c08ccd00080c100c3c30c307302
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 5869315217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd33340c100c0c30f0c30c1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33003c03e3c080c2c308033
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 8429315217
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f030803e30cc0cd3337c3000c0c300304302
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 9709315217
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0c200f8c330304ccd00c3c303004302
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 10989315217
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c03e30cc0c2cc08f02c308c02000b002c304030f0c00c13334302
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 12269315217
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f030803e30ccccd00c3c300304302
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14829315217
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340c100c0c30f0c30c1
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300ff0c2cc08f02030803e
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 16109315217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0f8c33c308f02030803e0c0b0c13334c0100c3c300307302
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 17389315217
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc03e30cc0c2cc08f02c308c02000b002c304030f0c00c13334302
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18669315217
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c0ff0c23c080c200f8ccd0c080c100c3c30c307302
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 23789315217
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0f8c3333080c2c30803ecc08ccd0c080c100c3c30c304f02
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 749331257
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c300c30ccd
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 749331277
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c300c30ccd
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c746M : Machine 4 := unpackMachine4 749331297
noncomputable def c746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c330303c0c0c330
noncomputable def c746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c30c0cc33330c00c33030ccc030f00cfc030c30c
noncomputable def c746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c746tlll c746tllr
noncomputable def c746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc1303343cc1cf304fcc1c3304ccc10030700c103307ccc1
noncomputable def c746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3343ccdcf334fccdc3334cccd0c33730cd03337cccd
noncomputable def c746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c746tlrl c746tlrr
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c746tll c746tlr
noncomputable def c746trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c2f030bf3020030b00c20cc0b3302c0c08c302f0c08f302
noncomputable def c746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfb033e30cfbc33e000fb003ec3308ccc2f3308033e
noncomputable def c746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c746trll c746trlr
noncomputable def c746trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf00f3303cfc0f3f00cc30333ccfbf33e300cc00f3
noncomputable def c746trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf33c3cff0f3033cfccf3
noncomputable def c746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c746trrl c746trrr
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c746t⟩
theorem c746tlll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlll.values = true := by
  decide +kernel
theorem c746tllr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tllr.values = true := by
  decide +kernel
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c746tlll c746tllr (by decide +kernel) c746tlll_closed c746tllr_closed
theorem c746tlrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrl.values = true := by
  decide +kernel
theorem c746tlrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrr.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c746tlrl c746tlrr (by decide +kernel) c746tlrl_closed c746tlrr_closed
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trll.values = true := by
  decide +kernel
theorem c746trlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trlr.values = true := by
  decide +kernel
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c746trll c746trlr (by decide +kernel) c746trll_closed c746trlr_closed
theorem c746trrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrl.values = true := by
  decide +kernel
theorem c746trrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrr.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c746trrl c746trrr (by decide +kernel) c746trrl_closed c746trrr_closed
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 749331337
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3c330f30c03c303f0c3f030030c3c0300c0c0f030330c
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc2000f83fcd00c0800c20c3343ccd3cf30ffcc0030433cd
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30f0cc333300cf80f3e0c0cc3f33
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 749331357
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190c08067000058e6416000f0940030f16939a3983c5a505cc80078b2c0000000c8060b4800018000000000601cb48000180019c01e2cb0ce58003c25
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce580004836416000120c147007865a751c01e196a8e60003862751d8b4a8c800a0f1674a000c000dc4800062d2a1a051d8b4a8ca8ea0f1674a
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1977832441230) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 11 3 5 0x1475000a3990751c0a3806751cc6416672c0030000), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1977832441230) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 749331377
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc030200308003e0030430cd000c0f03000c300c02
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 749331437
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc3fcf00f3c0fcf00cfc030f03c3c3f030000c0f03003cc3f0f0
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fcfc3f0ff3c03cf03f3cffcf0333c3ccf3f03c3ffc3fff000cf3f33c
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd3cf37f0cd0c334f0cd00f37fffc00307f3fcff3f0f3fc3fff00cc1
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff3000f80f3e0c0cc030200308ffcd03f343fcdfff340cc2
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 749331457
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0304cc1f304f3cfcf3c3c00c3c300cf3c01
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc33f0f833e030803e30f8f3e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 749331477
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0fb0c23c080c23308302c304ccdccf0030f0c033c0307302
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 749331497
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc03e0c080c230ccccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 749331557
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400c103304033c000c0f0303c0f0f33c
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc30330c3cc003e00c0800c203308033e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 749339217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190c08066000058e639c01da8b40030ed4831931c3b520e4cc58003b257396000ec95cb48000180000000006018b480001800000000c8040660076a2d
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc580004837396000120c1260076752649801d9d4a4c7000375a64996a424e80090ed4642000c000d8480005a9091a04996a424ea4c90ed4642
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711276033422) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b500018000), (unpackWindows 11 3 5 0x1264800931ce931cc93012600cc7396662c0030000), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711276033422) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 749347237
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c0c00c3030f0c00c1
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e030803e0cfbf3e
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 749347257
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b002f33400230080c1c307c0c00c3c30c004ccd
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cc03e0cf80c23c0bf02c30b33e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 749347277
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0bccd000b00203070c100c3c30f030ccd
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c3300f833efc080c2c30b33e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 749347297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334ccdf3340c1c307c3000c0c30f0300cd
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccfb0c2fc080c200f8f3e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 749347337
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc03e0c080c20cfbc0c030400c00c3c303030ccd
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 749347357
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf3030803e0cf8c0d3337c0c00c3c300304302
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 749347377
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef33430203080c100c3c30f030ccd
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 749347437
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3e0c08ccdf337c3c00c3c3003040c2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 749347457
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23337ccd0c0bc0100c3c30f0f00c1
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 749347477
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c13337c3c00c3c300307ccd
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c3300f833efc080c2c30b33e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 749347497
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc0c2f3343020304030f0c3c3c333403e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 749347557
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0c200f833e0304ccd00c3c30f0f0302
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3309355217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030803e30ccccd00c3c300304302
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 4589355217
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030803e30ccccd00c3c300304302
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8429355217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x331637bed94cc5bdefb653316000ec94000000320100016a46464cc5806fb6562f237bdf618bc80037d862f201bdf600030ed48b0000000006018b48000180000cfb522c18bcbdef7d8
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcc58df6cd33316f7db34c0663df6a2f019801da8bc0660df6a2f331601db34c0663ed45c6000d6a459280030003612000148c8c08066000058e01983b51718cc58000483
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7d86fb00767da83b52d48bdef1bde01bc0018000), (unpackWindows 4 3 5 0x198662c0030000), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 9709355217
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x661c0001638003000361293303b520e4000006430201980001638cc58003b25c396000ec95cb48000180000000006018b480001800000000c8040030ed4831
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x660076a2f661c01da8bd9265a909623316000120f0e58000483649801db14a4cc000375a00243b5190a4c90ed4642049801db1481265a90962
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94963994) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b500018000), (unpackWindows 11 3 5 0x126624c90012661cc93012600ccc396662c0030000), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94963994) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 10989355217
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00c2000f830330c3340c02000c0f030003040302
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 12269355217
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3defa25000177be8940088e977d00000000c804cc58003a250012f7bdf40004ddef7d0000000006018b4800018001a201d2f20004d2ef7d0
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3a4a2cc0005df448300014bd226c066007492f000c000d848cc58000483000c3a5e9140000064302019800016380003df4483
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86964805) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3a5c03a52efbbdef7bc0018000), (unpackWindows 4 3 5 0x198662c0030000), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86964805) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 14829355217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c0cc0f33003080fcd00c08003e0c3343ff00030430f0000c0f0300cfc003cd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 17389355217
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcc330cfc03ec308cc2c0f8f020c0b302c304030f0c00c133340c2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 749371237
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f7c0c00c3030f0c00c1
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e030803e0cfbf3e
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 749371257
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cfdf3f4002c0040c100c3c30f0330c1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200f8f02f008302cc0bf02
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 749371277
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40c100c3c30f0330c1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 749371297
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c30803ec0cff020c0b3023c080c2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 749371337
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd0c080c23033c0c00c3c3000300c1
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 749371357
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e0304c3d00c3c30f030cfd
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 749371377
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3e030803ef0f8cfdf3f7c0c00c3c300304302
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 749371437
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e0304cfd00c3c30f0f3cfd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 749371457
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f80c200fbc3ef3f40c133f7c3c00c3c30f004302
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 749371477
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080c100c3c30f0f30c1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 749371497
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc302030803e0304cfd00c3c30f0f3cfd
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 749371557
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c30f0f0cfd
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 749379217
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f80c200fbc3ef3f7c3d33f7c0100c3c300304302
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 749387217
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200fbc3e33f7cfd00c3c300304302
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 3309395217
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcfd000b00203070c100c3c30c004cfd
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc30803e30cff020c0b3023c080c2
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 4589395217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00bcfd000b0c100c3c300304cfd
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c03e30cc0c2cc08f02fc0b0c2
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 5869395217
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0ccc33303f0c23c0bf02030803e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 9709395217
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03c03e0c080c230cfc3d33f40c100c3c3030f7cfd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 10989395217
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3e00f8c3e30cfcfd0c080c100c3c3033f40c2
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 12269395217
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cc03e00cc00f0c080fd33f7c3000c0c3003040c2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14829395217
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c200f8c3333f7cfd00c3c300304302
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 16109395217
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff0f803e30f8c330c08cfdf3f7c0100c3c3003040c2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 17389395217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0c100c3c300304cfd
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03e30cc0c2cc08f02fc0b0c2
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 18669395217
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc0c200f8c3333f7cfd00c3c300304302
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 22509395217
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030803e30cccfd00c3c300304302
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 23789395217
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03e33f8c3333f430200c3c3003040c2
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 749411237
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd0c080c203303cc00c3c3000300c1
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 749411337
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03ccc00f30000c0f0303f0c0ff30
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc00f303f0c3fc30f0cc3f030330c3c0300c0c0f030f30c
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc20330833fd0fff403020330430fd03f30ffcc003043cfd
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc3f330c3cc3cf30c0cc3c33030f8033e03cf83333
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 749411437
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33030803ef3f40c133f43023ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 749411457
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c300ff0cfd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 12269419217
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x63800df6cb400000000c40100000c85f5064638b0000df2500665230c85c001990d2321700000000000c00e2c90000030000664c30c85c005990034a170
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7db5161a0000217d41808018e00000b0e000180003384800160d285f6500001285f5164000630c85f650001923217d94000000310602
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26004083769) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x648c7193b0063834a145f8638b0000090300018c31c64ec018e30c8517e00018c85f394800064a17ce520163800df45b8018e48c8517e
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x639100348c8718e44c30c321c639148c30c8718e44348c321c058e00349c4700638c30c711c018e48c31c4700638348c711d63910000d27f
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94709946683) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94723558994) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x34a148c84c3214a17cc85f0037c37db00348348c48c30c30c0000c0000), (unpackWindows 6 3 6 0x58058e00638638b000180000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26004083769) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94709946683) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94723558994) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 16109419217
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4302f3f43fd3ff43c1f0f7c0100c3c300304cfd
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3ff0f80fe0f0803e30f83fe
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 17389419217
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff433fd3cff403fd3c3f7f0fdc0ff7cfc103f070fc10030400303c0c3f030c030430fd
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc0b0f02f3c0bc30200c0b030203c08f002c000bc002ffff70ffd0fff4fffd0000bf002
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff8f0fefc3f800fe3c0fbf03ec03fbcfc203f0b0fc2c0f0800c2c030803c2f0f08003e
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff3ff0fffff0fffc0fc30ff0cffff033ffff83033c3ff8f3fefcff80ffe3fff8303f
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 18669419217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30203083fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc3300f80fe0ff8c3f
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 22509419217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cfd0ff43c100c3c3003040fd
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0f0803e03f8c33
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 23789419217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cc0c20ff43020f04030f0c00c133f43c2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 3309427217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0233f4302cc0b0c100c3c30030703d
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f3fe30cf03ec308cc200f83fe
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4589427217
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f3fe30cf03ec30803e0ff8f020c0b302c304030f0c00c133f40c2
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 5869427217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b30233f43023c0b0c103f7c3000c0c3003070fd
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333cc3300cf033c03f0fe0ff803ecf08fc203fb3fe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 12269427217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12ff6868067000058e000c000dc4800000643020001267fb740030e5fedd0000cff4c08ce58003ea501ae01cbfa00000003201002f2633fa0000000018072d2000060000bb18cfe8002e3933fa0000319fedd
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x52201c99fc068c98c67f01a239319fccec80039770001266af4c0670072d6701a2c6319fc003498cd47000c396aeec003318cd473396000120c003319f8f6000d267e3d800a0e5f8f60000c66ae6c00a0e4cd47
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27649367214) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe5f933ec67c0390e4c9318c6300018000), (unpackWindows 5 3 5 0x14019c672c0030000), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27649367214) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 16109427217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbcfd0c080c20307c3d00c3c30f004cfd
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff3ffbffe33fbcfe0ff8c33
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 17389427217
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffffe0ff8ffe30cc03e0c080c233f4030f0c00c1f3f7c3e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18669427217
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333ffbffef0cc03e0c080c233f4030f0c00c1f3f43fe
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 22509427217
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cc0c20ff430203f4030f0c00c133f43c2
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 23789427217
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff8c3333f430200c3c3003040c2
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 4589435217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c0b0c100c3c300304cfd
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cc0f0f3c0fe030b0c200f8c33
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 10989435217
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f00f3c00fe00f08003e0c0cc030203c0800c1000c0f0300c3f400c2
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 16109435217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030803e30cccfd00c3c300304302
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 17389435217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c00bc020c08cfdf3f40c100c3c30c304002
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3ff33fbcfe030b0c200f8c33
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 18669435217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc03e0c080c233f4030f0c00c1f3f4c33
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 23789435217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30cc0fe0ff8c3f0f0830203080c100c3c3033f403e
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 813283217
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3ef0f8c330c080c200c3c01030403e
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 877283217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c330308f02fc0b0c20c0b002f00b0c100c00c1000b302
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 941283217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3300f8c330c0803003040c2
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1069283237
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0330302
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 1069291257
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f800d00c00cc0304302
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 1069299257
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e030400d00c00cc0004002
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 1069307257
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f800d00c00cc0304002
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 1069331257
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f800d00c00cc0304302
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1069339257
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e030400d00c00cc0004002
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 1069347257
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f800d00c00cc0304002
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 1069371257
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d03330cc00c0c303033001
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c2c30803e0c0b302000b0023008f02
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1069379257
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c00cc300403d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1069387257
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b302030b00200f4002030403003330ccc304c02
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1069395257
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1069419257
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1069427257
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1069283277
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300330302
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 2349283297
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc30200c00cc03040c2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 3629283297
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8c33030400200c00cc0004302
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 10029283297
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8c33030400200c00cc0004302
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 16429283297
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0c100c00cc3004302
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 22829283297
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc30200c00cc03040c2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 1069283337
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30203f3000c10330400cc000c0033003cc003cc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc3cf30cfcc0f3e03308003e00cf83033
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1069283357
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303300c0800c2000f800c1000c000cc00c040c02
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1069283377
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300330302
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2349283397
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f04cc10f073ccc3303cc030730ccfc300c03c0030c0c3330c3c00cc
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf3fccf3333ccc0f30cc0fe0ff803e03083c20cf8333
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 16429283397
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16acc804ce5c631b74019d18c6dd00000003201019c0026cb0ce58131b740000000060000026d599800011b566600672631b74
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3000371200000190c080005664302019c0001638cecc63165933b204c5964ceca63165972f698c5965cbdc631659
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975013906009) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x674636caf339718b3bb8ce58000483019c98db2bc067462cee6019c9b5573806746d55ce019c98b3b98ce5812ceee
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce5c636dd7000c04daaec0034636abb339604db75dcbec6318b333ba04c62cdcbea6318b333ba98c62ccceec6318b3
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975282342067) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900413202) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d809b46d54dab6ace318a631026200240018000), (unpackWindows 4 3 5 0x19c672c0030000), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975013906009) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975282342067) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900413202) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c855M : Machine 4 := unpackMachine4 18989283397
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff833e03f83c20f04302030803e
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1069291437
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040fcc3f00c100f303c00c0c30f0c0c3c
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200fb302c334ccd0c08f02
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1069299437
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d00040c1c3040fc00c3c3030f30fc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200fb302000b0020c08f02
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 1069307437
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f80c2cc08f02c308ccd03070c103f0030f0c0c3cc3f0302
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1069331437
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc03ff00cfc0fcf0ff3c0f3f0fc3c030f03c3c3f030000c0f03003cc03cf0
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f3f0fcffcf03f3c3fcf000fcfccf0333c3ccf3f03cfffc0303c00cf00f3c
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33403cd0c33400c103304f0cd3fff00ffc0fff0f3fcff3f033fcfcff3fffc
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff303cf80cc2000f8303300c08ffcdfff340fcd3cf37f3cd0ff3400c2
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1069339437
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33ae000d99610b8003665019c01b19740030d8c939a3a03632505d08006c65d74200026eb210b8000ca4019c0026eb217c800018000000000601d7c800018033ae00032900000003201
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xce580004838416000120c00a0d8c74a051cc64a909d473192a42a3a83631d2a8e80003832051c01b20c80030003712019c0001639d08000058e0000c64a869d47006c832
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b1801b00018000), (unpackWindows 11 3 5 0x1085ccebd1d40028e8428e83a8e051c03380030000), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1069347437
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf300f833ef3343020308f3e
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1069371437
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33f3f430203080fc0304c3c00c3c30f0f0cfd
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1069379437
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfcf007c3c00c3c3030f00fc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cc0c233f7cfd0c0803e
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 1069387437
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cc0c2f3f430200f80c133f3cfcf0f0030f0c0c3c03f0cfd
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 1069411437
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200fbcfdfff00c133f4302
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 1069291457
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3304c0d30040c1c3070fc0ff303c00c303003f33fc
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cf03e0cfb33e030b0c20c0b3023c0803e
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 1069299457
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xb0c1303700100c00fcc3f00c1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200f8f023008302cc080c2
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 1069307457
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c30803e3c08302cc080c2000b0c130370fc00c00fc0307002
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 1069331457
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e30040c100c003c03f0c0d
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 1069339457
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0020c080c2030400d00c00fc0004c0d
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 1069347457
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f8c0d00c00fc0304302
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 1069371457
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f3c0103040fc00c3c30f0f0cfc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cc0c233f7cfd0c0803e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1069379457
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f83020308c3e30f7c010304cfc00c00fcf3f3c3d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1069387457
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3d00080c100c00fcc3f30c1
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1069395457
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330c080c200f80c130f4cfc00c00fcf3f3c3d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1069411457
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f8c3d00c00fc0304302
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1069283477
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300f8c3ef0f80c10c08cfc00c00fcf3f00c2
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 3629283497
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0c1000b00100c00fcc3f00c1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30cc0c20c0b3023c0b0c2
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 16429283497
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff0f803e30f8c330c0bc010304cfc00c00fcf3f00c2
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 15149283537
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x341796b76f0068033bbac3416d6b76f006835bbbac000000006020b78000ca401a00026eb006865bbbac
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82de0065bb20b7e5ad6ec82de0cb5bb000367779c0341600676f000301379c0000cddde7020b7b5ad6ec
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894832926140) c880tll c880tlr
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x34160cedf7cd05b5bb7df341796edf7cd058000483000c9bce1480036ef385234160025f7c06837775ce000c000e04806801375ce000179d0c0800026f3a190001bbce864000006430201a0000163806867775ce
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xcef2ddb5bb00339dddbbb8137dde69bcc196e5ad6b5a00240018000), (unpackWindows 4 3 5 0x1a0682c0030000), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894832926140) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 17709283537
noncomputable def c881tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcc3fc3cff0003f3c3f0000c003f0c0fc00ff0
noncomputable def c881tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffcc3ff03ffc3fff3f3fcfc3f033fc3cff00ffc
noncomputable def c881tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c881tlll c881tllr
noncomputable def c881tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002fff040002c000bcfc1c03040fc1c3f04ffc1
noncomputable def c881tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff02c3c0bcf023fc0bc302fc0080302c0c080f02
noncomputable def c881tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c881tlrl c881tlrr
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c881tll c881tlr
noncomputable def c881trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ec3f0bcfc2000fbc3c2c030803c2c0f080fc2
noncomputable def c881trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fe3c3fbf0fe00ff800fe0fcf8ff3effcfb00fe
noncomputable def c881trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c881trll c881trlr
noncomputable def c881trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30c0cff0333cfccfffefcff80ffec3ffbfffe
noncomputable def c881trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0cffff3ff0fffc30fffffcc303ffc0fff0ff
noncomputable def c881trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c881trrl c881trrr
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c881t⟩
theorem c881tlll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlll.values = true := by
  decide +kernel
theorem c881tllr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tllr.values = true := by
  decide +kernel
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c881tlll c881tllr (by decide +kernel) c881tlll_closed c881tllr_closed
theorem c881tlrl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlrl.values = true := by
  decide +kernel
theorem c881tlrr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlrr.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c881tlrl c881tlrr (by decide +kernel) c881tlrl_closed c881tlrr_closed
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trll_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trll.values = true := by
  decide +kernel
theorem c881trlr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trlr.values = true := by
  decide +kernel
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c881trll c881trlr (by decide +kernel) c881trll_closed c881trlr_closed
theorem c881trrl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trrl.values = true := by
  decide +kernel
theorem c881trrr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trrr.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c881trrl c881trrr (by decide +kernel) c881trrl_closed c881trrr_closed
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 18989283537
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc080c2fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc3300f80fe0ff8c3f
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 2349283557
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f043020304cc10f070fc0ff303c00c303003f33fc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccf33fccc0f03f83fe0f0803e0cf8c33
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 3629283557
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303020c0080302c0008c3c100008c00200f0400c1c030700fc000c000fc3000703c1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc300f003f8c3c2000fb00fe00f0800c2c0308cf0203c0b0f020fc0b03c2
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 4909283557
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30b3023c0b0023f040020c083c103070c10ff003003f30fccff33c1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333ccf3cff8c333fcf0feccf80fec0f83c2cf0803e0cf83fe
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 17709283557
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0b0302f00080002c0008f002c0f0700c100f0700fc000c000fc00307c3c1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc303f003fbc3c2000fb00fe00f0800c2c030bcf0203c0b0f023fc0b03c2
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 3629283577
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c02c0040c100c00fcc3f30c1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33cf08fc2030b0c20f0803e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 2349283597
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04302cff00c133040fcc3f03f000c3030c0f03fc
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fccff3303c3fe30cc33e0f0803e03f8cf3
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 4909283597
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190c0ac6300003026d8c0000c0acdb00003020000000c80400056712010000000060000026b3898019c0026ab0c630000302
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce58135b4f3396000120d7668000b27000c04d66ec06726b35c6019c00016380030003712000d59c5c49cbb00096d6
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81937154) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6b3ace200240018000), (unpackWindows 10 3 5 0x2cdb3976019cbb34ce5b6c6b18c63180030000), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81937154) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 15149283597
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e243020000000c804000567120100000190c09cbc80096b40000000060000026b3898019c0026ab1cbb80096d4
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x339604b739cce58135bcf339604b737cce58000483000c000dc480035671712019c9acd71800301359bb
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648853390) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6b3ace200240018000), (unpackWindows 4 3 5 0x19c672c0030000), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648853390) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 17709283597
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190c0ae6300003026dcc0000c0aedb80003020000000c80400056712010000000060000026b3898019c0026ab0c630000302
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce58135bcf3396000120d7768000ba7000c04d66ec06726b35c6019c00016380030003712000d59c5c49cbb80096d6
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81937154) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6b3ace200240018000), (unpackWindows 10 3 5 0x2edbb977019cbbb4ce5b6e6b98c63180030000), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81937154) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 18989283597
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c200f83c10c080c233f3cfc00c03f003f00c1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8c33f0cfc3f
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 1133291237
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c000c0304302
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 1133291257
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e03040cd00c000c0004002
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 1133291277
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80cd00c000c0304002
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 1133291297
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0cd00c000c0304302
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 1133291337
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c000c0304302
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 1133291357
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e03040cd00c000c0004002
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1133291377
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80cd00c000c0304002
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 1133291397
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0cd00c000c0304302
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1133291437
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c0c3000f00cd
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 1133291457
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c003c30040cd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1133291477
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b302030b002c334002c30403000f00c10334c02
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 1133291497
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c003c0304302
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 1133291557
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c003c0304302
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 1133291577
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c003c0304302
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 1133299217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e00340cd00c00010304002
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 1133307217
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03340300304302
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 2413315217
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc30200c00c103340c2
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 8813315217
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc30200c00c103340c2
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 15213315217
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0cd00c0c300304302
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 1133331217
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3020033403cd03f3400c1000c0033003cc00cc1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc3cf30cfcc0f3e03308003e00cf83033
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 1133339217
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303300c0800c2000f800cd000c00301003040c02
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 1133347217
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03340300304302
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1133355217
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc203f3403020030800cd000c000c10330403cd
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc3cf30cfcc033300cf80f3e0c0cc0f33
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1133371237
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff70c133040fd3030ccc00c3030c0300c1
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33eccf8c33030b0c20c0b3023c0803e
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1133371257
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c0cc0070c1
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200f8f023008302cc080c2
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 1133371277
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c30803e3c08302cc080c200080fdc3f40c100c0c0cc307002
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 1133371337
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c000c30300fd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 1133371357
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e030403d00c0c3030300fd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 1133371377
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80fd00c0c0c0304302
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 1133371437
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33f3f430203080c103f4c3c00c3c30f0f0cfd
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 1133371457
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f83020308c3e33f40c103f7c3c00c0c3cf007cfd
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 1133371477
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0fd000b0c100c0c3c03040fd
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 1133371497
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330c080c200f80fd33f7c3c00c0c3c0307cfd
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 1133371557
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80fd00c0c3c0304302
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 1133379217
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f83020308c3e33f7c3d03f40c100c3c0130f7cfd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 1133387217
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300f8c3ef0fbcfd0c080fd00c00c133f40c2
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 15213395217
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f030803e30cccfdf3f40c100c3c3003f4302
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 3693411217
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3073f000c0cf00fc0ff0
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd000b0fd3f0703d03f43fd
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f0b3c200f80c20c0b3023c0b0c2
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf303f83fe30ccff3
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 4973411217
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04ff000c03f0cfc00c1
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc08002c3f43fdcff7002
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf803ec3083c2cf0b03e
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf30ffb3fe30ccff3
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 6253411217
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c13fc00c100c03f0cfc30c1
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23c080c2c308302c3f43fdcff7302
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf300cf03330cc0fe00f833eccf83fe
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 2477283257
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02000b0020c080c1c30700c00c30300004cc1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccfcff8c3333cc0fec3f833ec30803eccf83fe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 2477283457
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c20c0b3023c080c1c30703c00c30303004cc1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333f3fe30cccf303fb0fec0f833eccf83fe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 3757283217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002300b0c100c30010304002
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e3c080c2c3080fe
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 15277299217
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c034ccd00080c100c3c3000070c1
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cf0c2cc08f02030803e
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 15277307217
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cf03ec30803e03f8f020c0b302c304030f0c00c133340c2
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 15277315217
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cd333430203070c100c0c30f0c00cd
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30cc03fc0fc0fe030b0c200fb0fe
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 15277339217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x639c0001638003000361200000190c08ccb8003d6573ae000f594066000058e019801ea9740030f54831931c3d520e5d7c80001800000000060197c80001800000000c8058e7007aa5d
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xccb8000ca773ae000329ccc58000483649801e9d4a4c7000376a7396000120c0090f5464293243d519081266a9093a01980026eb98e70009bae6499aa424e8126007a752
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111741210) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d500018000), (unpackWindows 11 3 5 0xe75cccbc9920024c73a4c7324c049803300030000), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111741210) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 15277379217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc233f7cfd0c080c100c3c30f007c3d
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30cfc3330fccfe30fbc3e03fbcfe
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 15277387217
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffcfe03f8cfe30cc03e0c080c233f4030f0c00c1f3f7c3e
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 15277395217
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f00f80fe30cfcfd0c080c100c3c3033f40c2
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 16557283217
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f80fe33f8c3330f80c200f80c100c3c010c0bc3e
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 2541283257
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c200f8c33030400200c000c0004302
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 2541283337
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc30200c000c03040c2
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 2541283457
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030803e30cc0c100c003c3004302
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 3821291217
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc30200c00c100340c2
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 3821331217
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc30200c00c100340c2
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 3821411217
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04ff0c0040c133c03f000c00f0c3c33f0
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3fd000b00203f70fd3f0403dc0f43fd
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f803e0cfb33ec3083c2cc08f02030b3c2
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cf30cccf33fcf0cf
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 8941283217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e00c0800c20330800c1000c0033003cc00cc1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0ffcc00cf00f3c3cf303cf830330c3cc33f3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 10221283217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00308003e0c0cc0c02000c00301003040302
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 15341283237
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0c133043023030ccc00c3030c0300c1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffccf8c33c30803e0cf8cf3
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 15341283257
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c0080c100c0c0cc0070c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303ff0c2cc08f02030803e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 15341283277
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc308f02030803e0c08002c0080c100c0c0cc307302
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 15341283337
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030803e30cc0c100c000c3030302
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15341283377
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30cc30200c0c0c03040c2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 15341283457
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc3ef0fbc3303080c10c0bc3c00c0c3cf00403e
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15341283477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002f00b0c100c0c3c0304002
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303ff0c23c0bf02030803e
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15341283497
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303fc302030bc3c00c0c3c030403e
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 15341283537
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x320182de06b5bd20b7b5ad6f482de0001bb0003037d9c001a0006fb920b7800d6f43416d6b7af0d05800debc341606b7af006801bdbac00000000600d0c8000da401a0d6f6eb000337b79c0
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd05801b7f7341606f5f7cd05b5bd7df3416000120c00376f3852000dbece1480680009caf01a0dedd738068000058e000c000e0480005e743020001bece86400000643020001d9d0c08068037d5ce
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124729881) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6fad6f40de801b6f6fbecfb79b5ad035a00340018000), (unpackWindows 4 3 5 0x1a0682c0030000), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124729881) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 15341283597
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30cc30200c0c3c03040c2
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21741283477
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0f0803e0c080c10f040c23ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcc3ff0fccff30ccffefffbcfe03f8cfe0ffbc33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 125283257
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c000c0004002
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 125283297
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e000c30200c000c03040c2
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 125331437
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f340cd3ff3ffc0304ccd
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e03083c200f80fe
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 125339437
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f340cd3337ccd0c34f0d0034c0df037f0d
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe0ff80c30f0803e0008302030833e
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 125347437
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c0c3000f00cd
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 125411437
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c3000c0c300fc3c3c
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300f80fe0ff83020308cfd0f040fdf3f43c2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 125419437
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c3000f0cfc
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0fe0f0803e0ffbffd0c083fd33f7cfd3ff40c2
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 125283457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0c200f80c100c003c3004302
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 125283477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c300f80c3030b3023c0b0c23008002c0080c100c003cc304302
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 125283497
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3020030800c10c30730c1300f0033c000c0c030000f0c33c
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3cc00c00c300cf8c33e0c00c30c3
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 189291217
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3030803e00340300304302
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 189315217
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0c200f8003003400200c00010304302
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 189371237
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff000303f0c3c0cf0cfc33303cc0c3000c30300cc00f0
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304fcc0f333cc03040ccc33330c303030c3c30ccc
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0b3fdc3f43fd0c0833dccf403dcf04fc1c0f40fd
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0f0c30ff80c3330c33eccfb3c2c3083c200f80fe
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 189371297
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd00040c100c0c3030330c1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c300fb003030c0c20c0b3023c0b0c2
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 189371477
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c3030f003d
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c30803e030ff020c0b3023c080c2
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 189371497
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00803d03f70fdc0040c100c0c3030f30c1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0c200fbc033c0bf02f008302cc080c2
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 189379217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0c200f803d00c0c010304302
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 189387217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c300f80c3030b3023c0b0c23008002c00b0c100c00c100f4302
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 189395217
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008002c00b0c100c3001030403d
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030f0c2cc08f02030803e
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1597283217
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f80c30c0803003040c2
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 2877283217
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e030c00200c00010304302
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 14397299217
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f0c080c200f800d033400100c0c300304002
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 14397307217
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 14397315217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 14397331217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33403cd0ffc000c10330430f00f3c00330000c0303003cc033f0
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00c30330c003f000f8033e00c0800c2033080f3e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 14397339217
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030200308003e0030400cd000c0303000c040c02
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 14397347217
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0cd00c0c300304302
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 14397355217
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c3033430200c0c3003040c2
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 14397395217
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030c0c200f803ff3f40fd33f7c3000c0c300304302
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 15677283217
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c30200c0c0103040c2
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 765283237
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c030330c0fc30c3f0000c0c030303c0cff0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc00c20cf043fc100c08003e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 765283257
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03e03cc0c2cc08f02c308c02000b00203040303033001c304302
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 765291297
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3040cdc334c0c00c0c3000300c1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e3c080c2c308033
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 765299297
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03370cd00040c100c0c3030330c1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300fb03303cc0c20c0b3023c0b0c2
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 765307297
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0c23c080c200f830203370cd030403030c0c0cc307302
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 765331297
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3304c0cd0cc33330c0030733300c0300330000c330300ccc3300c
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f303308003e33334030200308033e
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 765339297
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48f0cb6c002a3c32db1368ce739e04da239ce782b688e739e0ada339ce782b6880039e04da201ce78006a8000b2c00000000602b6480001804da2000e782b6880739e0
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26d39cf11415b4e73c45026c39cf11415b0e73c45356c39cf11409b0073c45056c01cf11415b0003c25002b3c32db00000003201356c000f094d5b0073c45
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290849132) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4f0cda600003c33758067000058e01ab39e19640000064302000c000dc4806a8e78659001339e19640048e78659002a01e196406a8078659002a39e196400ace78659
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56d39e22cc003000babb026c39e22cc15b0e788b3026d39e22cc000619ba9b026c01e22ccd5b000048300013c337580034f0cdd60001866d20c15b00788b3
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821087702) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 917863087173) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273c0e7800f139cc73980739e183c300018000), (unpackWindows 8 3 5 0x356c0ad809b00d5002a00240030000), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290849132) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821087702) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 917863087173) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 765347297
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0c23c080c200f830203370cd030403030c0c0cc307302
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 765371297
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0c23c080c200f830203f70fd030403030c0c0cc307302
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 765331437
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff0cfcf3f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f30cf83c200f80fe0c08fcdff37ccd0304ccd0f340c2
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 765339437
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c10037ffc33f3cfc3ff0001
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc33e03083c200f80fe
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 765347437
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0f0333c0fcf0f3f0000c0f0303c3c0fff0
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc00c20cf343fcd00c08003e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 765411437
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0c200fbcfd0304cfd0c08ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 765419437
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c133f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc03e03f83fe0c080c20ff4ffdfff43c2
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 2045283457
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf030803e30fbc010304c3c00c003c3004302
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 4605283457
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80f3030430200c0c3cf0040c2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 8445283457
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03ccc3e030803e0cfbcc1fc040c13cf00300cc0c3cf004302
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 9725283457
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c0100c0c3c3cf0301
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccc3e0c080c200f833e
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 11005283457
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80f3030430200c0c3cf0040c2
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 14845283457
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80f3030430200c0c3cf0040c2
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 17405283457
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80f3030430200c0c3cf0040c2
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 765283477
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03e03cc0c23c0bf02c308302c00bc02c30403030f00c1000b302
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 765291497
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c304ccdf334c3c00c3c30c0f00c1
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cf0c23c0bf02030803e
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 765299497
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d3337ccd00040c100c3c3030f30c1
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc03ef0cc0f3fc080c20c0b3023c0b0c2
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 765307497
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303cccf3c0f80c200fbc33f3340c13334c3c00c3c30f0f0302
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 765331497
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3030f033c
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc03ef334302030bc33
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 765339497
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd48c0a10b807a66500000190c09d080f4cd5da3a1a66a5040030f4cd5d01ae01e999617c8003d250001a66a464d7c8003d25842e00032b00000000180be52000060006b8000cac0000000c804ce8699a941
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7420002ef0e17c8000483000c002eeedd470f4c86a7420000e1a80670f4c86a35f2000120ccea699a74a751ccd4a908003699a74aa3a001ea0ca108000058e000c000dc48ce8007a832019ccd4a90a8ea699a74a
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648853390) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x699a00f43d300018000), (unpackWindows 13 3 5 0x42f935f3085c06bd1d433a8e8428e819d0751c03380030000), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 2) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648853390) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 765371497
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30c080c200f80c133f4c3c00c3c30f0f3cfd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 829291217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10030430c10cf04c3f0000c0c030303c0cff0
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc00c20cc343f0d00c08003e
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 829315217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02f034302cc0b0c100c0c010304c0d
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03e030b0c200fb033
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 829371297
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0c08c3df0f4cfd30040c100c3c30f0330c1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3c30803e3c0bf02030b03e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 829371337
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f333f4302030bc0c030400c00c3c303030c3d
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c1025M : Machine 4 := unpackMachine4 829371477
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cfdf3f400203070c100c3c30f0f0c3d
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c30803e03cff020c0b3023c080c2
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 829371537
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fe0ff80f303083c233f4ffd0c0803e
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 8509379217
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03ccc3e030803e0cf8f3df304c3dfc040300cc3c010304302
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 829387217
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03e03cc0c23c0bf02c308302c00bc0230f403003070c1000b302
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 829411437
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0c200fbcfd0304c3d33f4302
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 2173283257
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0c200f8c3e030400200c000c0004302
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 2173283457
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80f3030430200c003c30040c2
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 3453291217
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc30200c00c100340c2
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 14973283257
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230080c100c0c0cc0070c1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fc03e3c080c2c308c3e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14973283297
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c008c020c0b0c100c0c0c0304002
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcc3e030b0c200fb033
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14973283457
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e30f80f3030430200c0c3cf0040c2
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 14973283497
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bc020c0b302c30400200c0c3c0307002
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcc3e030b0c200fbc33
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 16253291217
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc343f0d0cf043fc10c034cff000304c0f0000c0c03030fc030c1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc3f3e003cc0cf300cf8333e00308003e0c0f80f3e
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 2237283217
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10030430c10cf04c3f0000c0c030303c0cff0
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f033cc300f0cc3c0f3e00308003e00cf800f3
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 3517283217
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cf0c23c080c200f8302c008c02c304030c0040c1000b302
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 8637283397
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc330c080c200c000c030403e
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 15037299217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c034ccd00080c100c3c3000070c1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3cf0c2cc08f02030803e
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 15037307217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cf03e03cfcf3030bccd0c080c100c3c30333403e
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 15037315217
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd33340c100c0c30f0c30c1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3cc03fc0fc03e3c080c2c3080f3
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 15037339217
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30078b4d01943c59cc4d050f1673184143c59cc4000000320100000000600d3a800018064ea00006000000f16719
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc000d448065000048e531800012380000064302829801e2d340698003c555326000f15400062ce302
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 869194500941) c1044tll c1044tlr
noncomputable def c1044trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19401e1968d080f1653a84203c594e80030f1653a01a18b3a0a8d0862ce82a84218b3a0a80680f1653a
noncomputable def c1044trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x829800266cc00300099ab329800266cc0698000aa7841401e1968ca600036628298000d9894c98000aa7
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 894695867994) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908912682) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 12 3 5 0x5326034e1081a1001a10530ca6420a341403280030000), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 869194500941) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 894695867994) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908912682) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 15037347217
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0030430cd0cf34f3f0000c0f0303c3c0fff0
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f033cc303f0ccfc0f3e00308003e00cf800f3
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 15037395217
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0c200f80f333f7cfd00c3c300304302
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 16317291217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d3ff04300d3cf04f0c10cf043fc100304cff03c004c0f0000c0c03030fc030c1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff0fcfc00ff0c0fc00f3033cc333f03cf8033e0ccf8003e00c0800c20c0f83f3e
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 21437283397
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80fe0f08302030803e03043cc3f300cc00c00f033303c1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fcff330fccf30ccc0f30fcc33f
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129
