import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c0M : Machine 4 := unpackMachine4 78571277
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 142571277
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 206571277
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f340320cc80cc0304cf000c0c3000300cd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 270571277
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 398571277
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 462571277
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 526571277
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f340320cc80cc0304cf000c0c3000300cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 590571277
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 718571277
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f340320cc80cc0304cf000c0c3000300cd
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 782571277
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f343320038c0100c0cf003300c1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 846571277
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03330cc0307cf00033c3000c0c3033c300c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc332ccc8f323f3403233343cdcf34c32
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 910571277
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc00e00ccc3303043cd00c0cf00330332
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1102571277
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33200380c100c0cf003303cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1166571277
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3300c1c30400c3030cf000c0c30f3c00cc
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00ccf3203cb0f2c0c8332cf34fcd00cb332
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1230571277
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc000e000cc00f30030403cd000c030f0003300332
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 94571277
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 286571277
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 414571277
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 478571277
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 542571277
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f340320cc80cc0304cf000c0c3000300cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 606571277
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33200380c100c0cf003303cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 798571277
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f343320038c0100c0cf003300c1
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 926571277
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc00e00ccc3303043cd00c0cf00330332
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1054571277
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ce00cc30e0cc800e03383c10f300c13fc003003c0cf003303cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1118571277
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33200380c100c0cf003303cd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1182571277
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cdc3070cc03040cdf03000c3030cf000c0c30f3c00cc
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f3cb0f233c800efccb3323ccb032ff340320cc80f2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1246571277
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc3ce0c380ce00cc33203043cd033003033c0ff00f3000e
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 110571277
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc103340c103330ccc307cf00030c3000c303033c300c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc300f833eccf8332ccc8fcd0f373cd00c8f32
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 174571277
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c103330ccc007cf00033c3000c0c3033c300c
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030ccb3323cc8fcd00c83cdc334ccdcf34c32
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 238571277
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370cc03070c1f3c000c00c0c3033c00cc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3323cc803e00cb0320f373cd3f34332
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 302571277
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c1c3040cc00c0cf0f3c30cc
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf323f34332ccc803e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 430571277
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f340320cc80cc0304cf000c0c3000300cd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 494571277
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3433200f80c100c0cf0033000d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 558571277
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c33200f80c100c0cf003303cd
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 750571277
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c03330cc33c3cf000c0c30f0c000c
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc332ccc8f32cf34fcdc334ccd0f34032
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 814571277
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300f8c3ef0f80c10f340cc00c0cf0f004332
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 878571277
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3340c103330ccc307cf00033c3000c0c3033c300c
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30ccf320ccb332fccbfcd00cb3cdf3343cd3f37c32
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 942571277
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc803e30cc0c100c0cf003303cd
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1070571277
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc33200f80c100c0cf003303cd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 1134571277
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f340320cc80cc0304cf000c0c3000300cd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 190571277
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f3433200f80c100c0cf0033000d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 446571277
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c33200f833e03300c100c033033c03cd
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 510571277
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cc030c0cffc03f03fc000c33c3f3003c3c3000c0c303cc3cf0
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0f073c103073013c070c13f303cccf330cc3c300cc3330301
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f2ccc8c320cc8f3200cb3cd3f34ccd03370cd0f37032
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c30ff80fec3f833e00fb03eccfb3fe
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 574571277
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c33200f80c100c0cf003303cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 638571277
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c03e0cf800303043cd00c0cf00330332
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 830571277
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0400cc0030430c10c3c0c3f0000c0c030303c0cff0
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc033e03cf800f300f3403320c034330d0fc34003e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 1086571277
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f300f83cd0cc80fe03040cc0f303f000c0cf03fc03c1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1150571277
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f833200f83fe0f043cc0304ff000c0cf003303cd
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1214571277
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8fcc03043cd0330ccc00c0cf03fc03cc
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f3c3f83fe00fb03e03fb3fe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1278571277
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fe0cc803e0ff83cc0304ff000c0cf003303cd
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 1281771297
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f34332033003033c00c1
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 2753771297
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 3265771297
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 3393771297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1033400103330cc0307cf00033c3000c0c3033c300c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0ccb3323cc8032c0cb3cd33343cd3f34c32
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 3457771297
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cfc330cc83cd00c803303040cc0004cf000c0c3000300cd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 3713771297
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0300cc000400c00c0c3033c0c0c
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c8033c0cc0f20f340320cc8cf2
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3905771297
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3969771297
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 4033771297
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 4097771297
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 4225771297
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 4289771297
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 4353771297
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 4417771297
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 4545771297
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 4673771297
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03330cc0307cf00033c3000c0c3033c300c
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c332ccc8f323f3403233343cdcf34c32
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 4737771297
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc00f00cc0320cc8c3303340cc0304cf000c0c3000303cd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 4929771297
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 4993771297
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0300cc030400c00c0c3033c0c0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cccf200c833203cbcf2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 5057771297
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00fcc0ff3000cc003200cc800f30033400cc0030430f0000c030300003003cd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 5313771297
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 5953771297
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc0307cf000c3c3033c300c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccc8f3200ccc320f373cd3f34332
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 7681771297
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f34332033003033c00c1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 9153771297
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 9665771297
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 9793771297
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c30400103330ccc007cf00033c3000c0c3033c300c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003f33230c83323cc8fcd00c83cdc334ccdcf37032
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 9857771297
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cfc330cc83cd00c803303040cc0004cf000c0c3000300cd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 10113771297
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f0300cc000400c00c0c3033c0c0c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c8033c0cc0f20f340320cc8cf2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 10433771297
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 11073771297
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03330cc0307cf00033c3000c0c3033c300c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0ccb3323cc8032c0cb3cd33343cd3f34c32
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
noncomputable def c80M : Machine 4 := unpackMachine4 11137771297
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc00f00cc0320cc8c3303340cc0304cf000c0c3000303cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 11713771297
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 12353771297
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370cc03070c1f3c300c00c3c3033c00cc
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc8033c0cc332cf34fcd30cb332
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 12673771297
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00ff3c80f233c80330f340cc0304c0c00c0cf0f030332
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 14145771297
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0cd0f3433200300cc00c0c3033c00c1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14209771297
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 14273771297
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f0f340320cc80cc0304cf000c0c3000300cd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 14465771297
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0cd0f3433200300cc00c0c3033c00c1
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14529771297
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc03203343cd0cc80cc0004cf000c0c3000300c1
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 14913771297
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c03330cc33c3cf000c0c30f0c000c
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc332ccc8f32cf34fcdc334ccd0f34c32
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15105771297
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x304300c0033003cc0c3c033f0000c03030003c0000c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000ccc033000fc03320033403cd03f340f32
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 15169771297
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0cd0f3433200300cc00c0c3033c00c1
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 15364971297
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f343320038c0100c0cf003300c1
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 15380971297
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f343320038c0100c0cf003300c1
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 15400171297
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3433200f8c0100c0cf003300c1
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 15412971297
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1be47648580002010000000c8050ba01ef7c0000f0bb5f010ba000f7c042e8f7bdf0000942ed43c0024000d0f000912ed43c0024025da80000000018042e80001e4000380037900024f85da8000392ed7c0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x490f85d6dc124000058f0490025d6dc12401f0bae000176c0e081240004bae0490f7c2eba485bdf0a5d9216001297648581f0a5d921607be14400012ed84900010bb6126485800f8519216f7be1440000064382
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98236701) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7c2e025def801f07bde07bc007c2ed25da00100018000), (unpackWindows 4 3 5 0x25242c1240000), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98236701) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15416171297
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3433200f8c0100c0cf003300c1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16705771297
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc0307cf000c3c3033c300c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccc8f32000cc320f373cd3f34332
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 16769771297
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1033400103330cc0307cf00033c3000c0c3033c300c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f0ccb3323cc8032c0cb3cd33343cd3f34c32
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 16833771297
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03330cc0307cf00033c3000c0c3033c300c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc332ccc8f323f3403233343cdcf34c32
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 16897771297
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc0307cf000c3c3033c300c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccc8f32000cc320f373cd3f34332
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 17089771297
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c30400103330ccc007cf00033c3000c0c3033c300c
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ff33230c83323cc8fcd00c83cdc334ccdcf37032
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 17153771297
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03330cc0307cf00033c3000c0c3033c300c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f0ccb3323cc8032c0cb3cd33343cd3f34c32
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 17217771297
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370cc03070c1f3c300c00c3c3033c00cc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff003300c03fccc8f323f34c320cc8003
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 17345771297
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c03330cc33c3cf000c0c30f0c000c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc332ccc8f32cf34fcdc334ccd0f34c32
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 17473771297
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc0307cf000c3c3033c300c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccc8f3200ccc320f373cd3f34332
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 17537771297
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03070c1333700c0330cf000c3c30f3c30cc
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300fff3200ccc330ccb3323f37fcd30c8f32
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 17729771297
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc0307cf000c3c3033c300c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccc8f3200ccc320f373cd3f34332
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 17793771297
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cdc3070cc0304ccdf03300c3030cf000c3c30f3c00cc
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03ff3cb0f233c8033fccb3323cc8c323f37fcd0cc80f2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 18049771297
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3040cdc0070cc00040c1c033cf00033c3000c0c3033c00cc
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fcf320ccb332000c032c0cb3cd33343cd3f34c32
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18113771297
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370cc03070c1f3c000c00c0c3033c00cc
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf32000cc03c0c8332cf34fcd00cb332
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 18305771297
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc332000cc0303300c100c0cf000303cd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 18369771297
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f34332300c0c100c0cf0033000d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 18753771297
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03070c1333700c0330cf000c3c30f3c30cc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fcf32fcc8033f0c83323f37fcd30cb332
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 19009771297
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc3cd0cc803303300c100c0cf000300cd
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 20481771297
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cc83c10f3403f0f30ff00330cf000c00f00fc00c1
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21761771297
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f34332033003033c00c1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 23105771297
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3300c1c304c0c00c0cf0f3c00cc
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f2c00cf323f34332ccc80f2
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 23169771297
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3340c1c330001c30400c3030cf000c0c30f3c00cc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c03f03cb0f2000c332ccc8032cf34fcdc0c8f32
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 23233771297
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3300c1c30400c3030cf000c0c30f3c00cc
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fc0f2c3c80030ccb332cf34fcd00c8f32
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 23425771297
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c03f03c83cd0cc80030304c0c0330cf000c0c3000300cd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 23617771297
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc33203cb00303300c100c0cf030303cd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 23873771297
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133340ccc3300c1f3c300c00c3c3033c0c0c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc0f2c3c80330ccb332cf34fcd30c8f32
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 23937771297
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340c1c3043cd30300cc00c0cf0f3c30cc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03330cfc33fcc80f20ccb3323ccb0f2
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 24065771297
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33203cb03303300c100c0cf030303cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 5313771397
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf000c3030cc83cd00c80f20304c0c0330cf000c0c3000300cd
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 18113771397
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd03340c1c3070cd033000c3030cf000c0c30f3c30cc
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcc0cc030c0cf03000c0f2c3cb332c0c83323ccb003
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 4097771397
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c00f000c0320cc830303340cc0304cf000c0c3000303cd
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16897771397
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccd03070c10f3700c0330cf000c3c30f3c30cc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03fcc0cf03030f003300cf320ccb332000c303
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 830571397
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc833e0cccf0d3304fc130343cd
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 5953771397
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f37ccdc304ccd0f370ccf0300ccf3c0030f0c0cf0c0300c1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ff33303f333f0cc3333ccf03333cbcf23ccbc320ccb332fcc8c33
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 8513771397
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c0c03300c1003300c00c3c3033c0c0c
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc330ccc00f33c803330cbc320cc8c33
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 9793771397
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303c3cd0cc8cf203300c100c0cf0f03000d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 18753771397
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03300c1333700c00c3c3033c3c0c
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330fcc33f0c833233cbc33
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 21313771397
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33233c833303300c100c0cf0f0303cd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 22593771397
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340cc03040cd003300c00c3c3033c3c0c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc330cccc3f33c803330cbc320cc8c33
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 3457771397
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc0040c1333700c00c3c3033c00cc
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc3330cbc320ccbc33
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 4737771397
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdc3370c103343cdc33000c0330cf000c0c30f3c00c1
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff3330cc033c0ccf320ccb332fccbc33
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 8577771397
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c3320ccccf303300c100c0cf030303cd
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 17537771397
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc33333ccc33f0c8332f0cfccd0304ccdc030030f0c0cf003303cd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21377771397
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc3f300c13fc00cc00c00f033c0ccc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff30cc833333cfc3f
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 206571457
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc103f0c010304cf000c303030c003c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e000c33203343cd00c800e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 590571457
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f00c3c0c330000c0c030330c0cf30
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0430c10f3040cfc30fc0cff0003f000c1
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c142tll c142tlr
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c0cc300f0c0f030300c03030030c0f0e00cc8030e0fc34300d0f034330d00f340003
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 846571457
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034ccdc304c010304cc103f3cf0c0f3c3000c303033c30fc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc0f3cc38c0e0c38033003b3323cc8c32cf34fcd0ccb00e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1230571457
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc030e00f340332003cc00c10c30430f0000c0c030003f0300d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 94571457
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf0cfc333000c30300cc30f0
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cff0c013c070fcc0f333c03f03fc
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f373cd3f34f0d3304fc13034ccd
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c30e3cc800ec03b30e
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 158571457
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3cf0c3c0cf0cfc33303cc0c3000c3030f0c3f30
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc07301000700130070fc0ff333cc0f033c03f33fc
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcdc334ccd0f34c0d3c34cc103070c13f040cd
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030c3b30e000cf320038332c0c8c32cccb00e
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 222571457
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c33f0ccc0f3000c303030c30f0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073fc3004f0103f30fcc0f033cccf03fc
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c8ccd0f373cd3c340cd3304fc130370cd
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f30e000f003003b00e0ccb3323cc830e
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 414571457
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf0cfc0ff0ccc30f000c303030c0cf0
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073fc3004f0103f30fcc0f033cccf03fc
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd3c340cd3304fc130370cd
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cc38003c00f00eccc8f32003830e
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 478571457
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f03fc0cf0fcc30f0f3c0330ccc0c3000c3030f0c0f30
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3004f01cff0001c0040fcc3f033c00f303cccf03fc
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccd03370cd0f3700d3034fc1c304cc10034f0d
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030c3b30e000cf320038332c0c8c32cccb00e
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 542571457
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff0c3c0cf0f3c33303cc0c3000c3030f0c3f30
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103043fccff0c01ccf00fc00f303c0cf30fc
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c8ccd0f373cd3c340cd3304fc130370cd
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c30ecc380033cc800e30c8332cccb00e
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 606571457
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f000c133fc03cf030fc000fc0c3c0cf30303c0cc30000c0c03030cc0ccf0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c030e00f34033203c383c0d0cc343fc10f30433c10c0343f0d
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 734571457
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf0cfc3f30c3c0cf0f0c333000c303030c0f30
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070fc0ff33fc0cf333cffc003cc0f00fc
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340cdc334ccd3f04c0d03070c13304f0d
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf30e00cf033003b00e0ccb3323cc830e
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 798571457
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f00c3c0c330000c0c030330c0cf30
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc043c010cc040cfc30fc0cff0003f03001
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c153tll c153tlr
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc0f0e000cc0c0e00cc8000e00c383f0d0f034330d0ff0430c10f30433c10c03403cd
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 862571457
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cdcc03403cdcc30400c10c304300d303f3f0f0003f030f0000c0c0303c3c3c0fc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0cffc330f0cfc30e030cf3c3300c38f332fccc803323cf37f3cd0ccc8c30e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1054571457
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf0cfc0ff003c30f000c3030ccc0cf0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043fcccf00fcc3f33fc
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0d0f073c13f04f0d
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cc38033c0cf00eccc8f32003830e
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1118571457
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f03fc3ff0c3c0cf000c3030ccc3cf0
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cff0c013c070fc0cf333c03f03fc
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd3c340cd3304fc130370cd
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cc38033c0cf00eccc8f32003830e
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1246571457
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c1033f000c133fc03cf030fc000fc0c3c0cf30303c0cc30000c0c03030cc0ccf0
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3030cc030e03c3800f300f34330d0fc34300d0cf043fc10f0340332
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 238571457
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cdc304c010304cc103f3cf000f0c3000c303033c30fc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33e00fb03eccf8332ccc8fcd0f373cdc0c8f32
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 878571457
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0f00fcc3f0cf000c3030f0c3cf0
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f34c0dc304cc1f304ccd
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbf3200fb332ff37c320cc8f32
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3e0cfb33e3cf8c33
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 126571457
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010ff33fc30040fcc0f033cccf30fc
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0dc304cc13f04f0d
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3ccf80c3c30f03eccc8f3200f833e
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 190571457
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fc0cf0f3c03f0ccc00f000c30300cc30f0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c1c3f03fcc0f333c03f33fc
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3730d3c34ccdc034c0dcf04fc1003430d
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f33e030f0c300fb03e0ccb3323cc833e
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 254571457
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c043fcccf00fcc3f33fc
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f373cd3f34f0d3304fc13034ccd
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c33e3cc803ec0fb33e
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 446571457
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cf0f3c33f0ccc0f3000c30300cc30f0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043fccff0c01ccf00fc00f303c0cf30fc
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd3034f0dc304cc13f040cd
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f33e030f0c300fb03e0ccb3323cc833e
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 510571457
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff0f3c30f033c03f0fcc33303cc0c3000c3030f0c00f0
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301cff0c01cc040fcc3f033c00f303cccf03fc
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cd3c340cd3334c0d0c373c133043c13f0730d
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f33ec0f833e030f3323cc8c3200cb0320cc803e
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 574571457
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c043fcccf00fcc3f33fc
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f373cd3f34f0d3304fc13034ccd
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c33e3cc803ec0fb33e
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 638571457
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c1033f000c133fc03cf030fc000fc0c3c0cf30303c0cc30000c0c03030cc0ccf0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0cc30000c033e03cf80c0300f34330d0fc34300d0cf043fc10f0340332
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 830571457
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c133fc000fc0030430f0000c0c030303c0c3f0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cc8033e03cf83f0d0ff04300d0cc3403cd
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1086571457
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3030ccc3cf0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043fcccf00fcc3f33fc
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0d0f073c13f04f0d
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccf80f3c3cf03eccc8f3200f833e
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1150571457
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043fcccf00fcc3f33fc
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0d0f073c13f04f0d
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccf80f3c3cf03eccc8f3200f833e
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1278571457
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430c133fc000fc033f0ccf00f3c0c0f0000c0c0300c3c0c3f0
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc033e03cf80cf30fc3403cd0ff04300d0cc340332
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 78571477
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033cc8c0e0ccb3cd3f37332c3070fc0307cf000c0cf003f03cd
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 142571477
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1033400103f30fc0307cf000f3c3000c0c3033c303c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030ccb3323cc8032c0cb3cd33343cd3f34c32
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 206571477
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cd03f30fc0307cf000f3c3000c0c3033c303c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c332ccc8f323f3403233343cdcf34c32
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 270571477
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0e000f3323f343323cc83cd03070c103f003033c3cf0c3f33cd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 398571477
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30703c03f30fc33c3cf000c0c30f0c003c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c332ccc8f32cf34fcdc334ccd0f34c32
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 462571477
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd03070c1c0070fc0004c01c0f3cf000f3c3000c0c3033c00fc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033038003003b3323ccb00e30c8032c0cb3cd33343cd3f34332
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 526571477
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc0307cf000c3c3033c303c
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003ccc8f323038c320f373cd3f34332
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 718571477
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30703c03f30fc33c3cf000c0c30f0c003c
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc332ccc8f32cf34fcdc334ccd0f34c32
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 782571477
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd30040c1c3040fc00c0cf0f3c30fc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c038c0e00ccf323f34332ccc800e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 846571477
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc0307cf000c3c3033c303c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccc8f323038c320f373cd3f34332
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 910571477
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03070c10f340fc00c0cf0f3c30fc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303b03330ccf32ff34332cccbf32
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1038571477
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc33230380c100c0cf003f03cd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1166571477
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370c1c3f00c1333703cf0f0cf000c3c30f3c00fc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b033fcc8cf2f3c8332ccc8c323f37fcdf0c8f32
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1310571477
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33230380c100c0cf003f03cd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 7710571477
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33230380c100c0cf003f03cd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 8990571477
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1300f000fc0000430f0000c030303c0c0003c
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc0c803320c03800320c33730cd00f343032
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 10270571477
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3340c103f30fcc307cf000f3c3000c0c3033c303c
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fccc8f32303b03230c8fcd0f373cd00c8332
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
