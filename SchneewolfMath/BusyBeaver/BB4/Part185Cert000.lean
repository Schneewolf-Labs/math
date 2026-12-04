import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c0M : Machine 4 := unpackMachine4 191257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x83c203c4030033000d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 64199257
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800303c4030033000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 128199257
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340c20f0803100c000c03300f1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 192199257
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300083c203c4030033000d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 256199257
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800303c4030033000d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 384199257
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800303c4030033000d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 448199257
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340c20f0803100c000c03300f1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 512199257
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300083c203c4030033000d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 576199257
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800303c4030033000d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1984199257
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03343c200cc0f100c0c30033000d
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4544199257
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0803303c400d00c0c3003300cd
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 8384199257
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03343c200cc0f100c0c30033000d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 9664199257
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03340c20f0803103c400c00c0c30033000d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 10944199257
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0803303c400d00c0c3003300cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 21184199257
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3c203343cd00cc3f10f300f10fc003030c00f0033000d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 22464199257
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c200cc0f100c0c30033000d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 771399257
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc00d03083c200c4c3100c000c03300f1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 774599257
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c203380f100c00cc30c400d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 777799257
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c200380ce03c400d00c00cc30c4002
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 790599257
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce000cc000d0330803c20c0c40331000c0030c0033000f1
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 796999257
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33000cc033300f3803c2003380fce0ffc430f10cfc43031000c000cc003c4000d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 803399257
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4031c0c4c3130300cc00c000cc0330cc
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc203fb0fe33083c200340c2c30b3c2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 806599257
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f80333f083c2cf080fe00340f1c3c70cc00c00cc30c4c0d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 809799257
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf10034c3100c303003300f1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 825799257
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c203f80f100c00cc30c400d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 835399257
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc020f083ce03c4cf100c3030033000d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 841799257
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce00cc00e30083c20338cf100340cc00c303003c4002
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 851399257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10333000f10c3c4030c000c0c03003cc000cc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03ce000cc30ce03c34300200f083cce
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 860999257
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7c0cc003c700cc000c0c03000330c0cc
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0b03c230f083002cc3c4000dc003403c2
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c28tll c28tlr
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccc003330f3bc3ce00f3b33c23cf0bf3c2c0f380f33
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 867399257
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c70cc00c30300330ccc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3fecffb3c2c034c020f08fc2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 873799257
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300bcf100340f100c30300330cf1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefffbcfe0f0bc3e33f83fe
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 896199257
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc00d00c00cc03c43c2
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 4864199257
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c03c200334000203f0800f100fc400cc000c000f000f30000d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 15104199257
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000fc03c20003400cd03f0803cc003c400f0000c030300033003f1
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 18944199257
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033000fc0fc20033403c2000cc00f100fc400cc000c000f000f30000d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1088199257
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0803303c4030033000d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1152199257
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300340c20f0803100c000c03300f1
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1216199257
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3000cc00f300fcc000d000c000cc003c403c2
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 256239257
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800303c4030033000d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 851439257
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40ccc003c430f130fc0cff0000c0c03003cc000cc
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3300f380fce000cc3f02000340f0d0c00803c2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 854639257
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33300c0c3330cc3c33f000c3030ccc000c
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f1c3c4cf10cc73310f333cc00c4f31
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c2c308cc20f34c02003430d0334f02
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccc3ce3f080cec33b3ce
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 861039257
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300200f0b000dcc3c4000d0c00bc0cc003c400cc000c0c0303033030f1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f33f00cc0f33cfccfc3ce000cc03ce3cf0bf3c230f38c033
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 883439257
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd9ede051f460000814000c000e0518c6000081400000000600cfa0000180a3e800010328c60000814
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e000f34400067b728101a000014368c8000028133e801e75d1f44000028163200000a040000003281
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15981464) c42tll c42tlr
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3e801c9fac00367aa7c333e801c9fadf478003a4aa3180015909f460005642000c0029f0c0030079ebe019e00028a80678f3da2a33e80015889f4d000396500000194c0800076e5302a3e800158898c60005642
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27933267293) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf3d00f39edc0018000), (unpackWindows 9 3 5 0x51f433e8fa3c067be8ca318c6300030000), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15981464) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27933267293) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 886639257
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f1c3c403103c4cf10f300ccc33000c00c3030c0333cc
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c0cc333cff8fc20ff80330f0b0c23308c0203343cd030b3c2
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 896239257
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cc00d00c00cc03c43c2
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 3853063257
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00083c203380f100c00cc30c403d
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 157063257
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3c203380f100c00cc30c403d
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 221063257
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c03d03083c200c4c3100c000c03300f1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 413063257
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10fcc400f10c3c430310f0c400cc000c00c30033303331
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303c0c0cce00f380fce03cf403c2000f40c3d00cf400ce
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 477063257
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x359402c9db0ca50005764b2940015d9006500b276c01ac5931d50d6b164c754000000006000030003714000c5931d52d6b164c754
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19c02cb6c4065164caa935945932aa6d65164caa9019c00012354a7000089533920000a054e880002810000000ca04000164ca99
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3119489165164) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb5ad2656ca80034995b2a01ad2656ca8d6b4995b2a00000194c080004995302b59c02cb6c4ca70005cc9b29c00173240670005926
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb29402c98ed4a70005946000c02c98ecca500b263b01ac596d4e8d6b165b53a359402e54ead6500b953a000c596d4ead6b165b53a
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27112740154) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 921002782129) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb22c9800140018000), (unpackWindows 12 3 5 0xb5ac6b5806b294e019d6b28d65594a329403280030000), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3119489165164) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27112740154) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 921002782129) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 541063257
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc400f10c3c40cf1003300ccc000c0033003cc03031
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c03ce03f3803030300803c2000f4033d03cf400ce
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 605063257
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc43ff1003c430f10f3c43c310ccc40ccc000c000cc0c0c43f31
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0303f3800030300c00ce033380f3d030f4033d00f0803ce
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 797063257
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f3300f3803c2003380fce0ffc430f10cfc43031000c000cc003c4003d
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 861063257
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c203c70f100f70cc00c700c00c000c0330c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0ce0ccf3333f0bfc2f3083c2cf080ce
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1117063257
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f10c3c40cf10f3c43031000c000cc0333000f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300f380fce00ccc03c2000f4033d03cf400ce
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1181063257
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0cc200f0800ce0c0c400f1000c0030c00330003d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1245063257
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf43cf10cfc43ff10c0c400f1000c000cc0333030f1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f300f380fce03cf403c2003380333
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3885063257
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0f3f083c2cf080fe00f40f1c3c70cc00c00cc30c7002
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 125063257
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203f80f100c00cc30c403d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 253063257
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203f80f100c00cc30c403d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 445063257
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c0ffe00f0c03c2000f40f3d003f833f1003c40cf103330003003cc000cc0c0c43ff1
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 637063257
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf400f10cfc43ff10c0c43c31000c000cc033303f31
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0c0303c0c03c3033f80ffe03cf403c2003f80003
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 765063257
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403d3333ccc00c00ccc330c31
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1277063257
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300f0800fe00fcc00f1000c000cc0c0c4003d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1293071257
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce033c0c200f4c020f0803103c400c00c30300330cf1
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 2573071257
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc020f083ce03c4cf100c3030033003d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 7693071257
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0330c00c30c3000ccc0cc0000c000c0c03000cc3000c
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1003c700f10c3c40031033330ccc333330031
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c20c00800c2c0308033d333c4003dc00f7033d
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00f3b03ce0033cc3c20f30803c2c0f0833c2
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 8973071257
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce0033c0cc2000f4300200f080331003c4030c000c0c0300033030f1
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14093071257
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc00c7031c030c0c00c303000300cc
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce03ff3c23f083cec308cc200f4c0203083c2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15373071257
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3008cf1f3c403dc3300f100c303003330f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfceff380ffff083ce0f0b3c23f0b3ce
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 20493071257
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x640900035d780006834dd40f001900034dd5801a4000d37560641500085d280000000000c010246000003000001800034051a41500085d28
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6834dd3d04069000d755250001834dd3d05a4090000d919000000003140401900000090d1902400036464019000d75525
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461833538592120) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4dd3da6a0064000d95898069000365626690240003793800000031460201a40085d555406900034c975190240000180800004dd3da1a
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x415280000861c64160000d3676905800034d9d025e00000d0f69054000d29d8641500084a7669054002129d9054a00002137
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110041357306486) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1718022002005) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x8434dd0034c000d0000c0000), (unpackWindows 9 3 6 0x1a69054641501a400190690246409000180000), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461833538592120) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110041357306486) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1718022002005) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 23053071257
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc020f083ce03c4cf100c3030033003d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 221071257
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c300200f0803ce003c430f1000c0c03000330003d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 413071257
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66000048d3312000e66589b4eb3ab80000000ca040003951281000ce5458500004dca898000000006018930000180000c000d85189b0073ab8
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30e6e533000d59b94cc0664eb3726331239baca8cc4d66eb2a00000194c080002a25302331239d6764cc4d6759d933120000c080660073726
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27461985477) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3a8e759d6601cdca8d66e1cdd37280018000), (unpackWindows 4 3 5 0x19866240030000), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27461985477) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 541071257
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc0033300cc303330f30000c0c03003cc0cf30
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c70cf1333c430f13333000f1c03c40cf1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199884) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00b0c02330083002c00f40f3dc3cf40c02
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0c0f03c3c0c03cec0f08c3c20cf0b03ce
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199884) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 605071257
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30e7063b0001065100c0004e0ca1b0001442100c067007382e0000842100c000328840333960000c08067000058d3396000e664003000371400000000601cb300001800000000ca040000065302
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x419400e639c27063288a21084200018000), (unpackWindows 4 3 5 0x19c672c0030000), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 797071257
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03ccc03c2000f4300200f3830f10cfc400cc000c0c030003c43ff1
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 861071257
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0803c2c0f0b003dcc3c4003d0c00b00f1f033000f1c03300030300c000cc3033030f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccfc3cec0f38c3cefcf0833c2ccf08f3c200f380f33
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1117071257
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf10c3c400f1c03c40cf1c3330c0cc0333000cc000c0c030c0330cccc
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ccccf33c0f3833c200f380f33c0f08300200f080f3d000f7003dc3cf4c3c2
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1245071257
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30e706bb000106d520c0004e0da9b000154a520c067007382e000094a520c00036a948333960000c08067000058d3396000e664003000371400000000601cb300001800000000ca040000065302
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41b500e639c2706b6a9aa5294a40018000), (unpackWindows 4 3 5 0x19c672c0030000), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1325071257
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c403103c70f1c0300cc00c303000330cc
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3f083fecff83c230080c2c30b3c2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2605071257
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c3fecffb3c230083c23f0803dc3c4cf1c330030c0c00cc03c703d
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 7725071257
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe333c03d30083c203300f100c30300c30cf1
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 9005071257
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf100f403103c70f1c0300cc00c303000330cc
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe333f3c23f083fec308cc2ccf4c0203083c2
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 14125071257
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c403dc3c703103c4cf1c333c0c033000c00c3030c030031
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff83fecffbffe3f083c2cf08cc2030b0c2f30bfc2
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 15405071257
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0083c23ffbc3df3c403d03c4030c0c00cc33c4c02
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 23085071257
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc020f083fe03c4cf100c3030033003d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 253071257
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c300200f0803fe003c430f1000c0c03000330003d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 637071257
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30e7163b0001165100c0004e2ca1b0001442100c06700738ae0000842100c000328840333960000c08067000058d3396000e664003000371400000000601cb300001800000000ca040000065302
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x459400e639c67163288a21084200018000), (unpackWindows 4 3 5 0x19c672c0030000), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1277071257
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc300200f0803fe003c430f1000c0c03000330003d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 67479257
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f43c20f380f100c30300330cf1
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 73879257
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c030f0800e0338cf100f40cc00c303003c4002
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 83479257
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1c03c430f1333300cccc333000f1c0330cf30003300f30000c0c030c3cc0c0cc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c33c300f38c3c20cf0b03ce00f080f3dc3cf4003d333c43cf1c00f703c2
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 99479257
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecffb3c2c0f43c23f08cf103c70f1c330030c0c00cc333003d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 105879257
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cffefffbcfef0f8cfe0ffbc02f3c403d03c4030c0c00cc33c43c2
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 128279257
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c40cc00c000cc0330cc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f3c23f08cc200f40c2c3083c2
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 192279257
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2300f0020f0b3c203c70f100c00ccc33003d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 256279257
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc03cf08fc2000f0f100f70cc00c00cc03c43c2
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 384279257
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f40c20f0803100c000c03300f1
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 448279257
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0303c4030033003d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 515479257
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030f0800e03c4030033003d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 518679257
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0c20f0800e00c40f100c000c033003d
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 521879257
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3c2003803d00c00cc03c4002
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 525079257
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0800e000c03d00c00cc03c4002
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 531479257
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030f0800e03c4030033003d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 534679257
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0c20f0800e00c40f100c000c033003d
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 537879257
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3c2003803d00c00cc03c4002
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 541079257
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0800e000c03d00c00cc03c4002
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 550679257
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c3100c00cc30c40f1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcfe300c0fe00f8c3ef0f8cfe
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 553879257
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c403d30080f100c30300330cf1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefffbcfe00fbc3e33f83fe
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 557079257
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030f0803e03c4030033003d
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 566679257
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030f0803e03c4030033003d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 569879257
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0c20f0803e00c40f100c000c033003d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1856279257
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c0303c4030033003d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 4416279257
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c2300c03d00c00cc03c4002
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 10816279257
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c2300c03d00c00cc03c4002
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 23616279257
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c20f08c0300c40f100c000c033003d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 4544279257
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ffc230cf3c2c0083c23f08cfdc3c403dc330030f0c00cc03c7cfd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 771479257
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031f0c40cc00c000cc0330cc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfc233383c200f40c2c30b3c2
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 774679257
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf3c2c0f43c23f080f1c3c70cc00c00ccf0c403d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 777879257
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3338c333f083c2cf0b00e00f40f1c3c70cc00c00ccf0c4002
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 787479257
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f43c2333bc3100c030c03300f1
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 790679257
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfcce0f08cce30ccf3df0f433d03c40300333c3100f7f3d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 793879257
noncomputable def c123tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cb48000281ec520000a0400b4bd97540599edfb32000b17d9754002dbf65d500667a5ecc80599e97b32006600becc8000000006000030003714059802fb3200667b7ecc8
noncomputable def c123tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cbefa5edc9ec7be97b725cbe80bedc9000dbf66ac400b6fd9ab1ec7a02fb72400b17d9ab1000d2f66ac7b1e8000895019c0001635cbe8000895000c5f66ac400b4bd9ab1
noncomputable def c123tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c123tlll c123tllr
noncomputable def c123tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7b35b1a33960017c9bb1efb7e8edec7be97a3b5cbefb7e8ed00000194c09cbe80be8edec7a02fa3b41677a5e5e5ec7bedfb72416700be5e5059dedf9795cbefa5e8ed
noncomputable def c123tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb4bd263a000dbf498e800b17d263a059dedfa4b800317d263a000d2f498e80677a5e92e059de97a4b806700be92e5f620017c9a3d88005f26059c02fa4b80677b7e92e
noncomputable def c123tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3085262937894) c123tlrl c123tlrr
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975411797449) c123tll c123tlr
noncomputable def c123trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xce5cbd2f76b3972f4bdd97d897d2f7633965f4bddace597d2f768f625f4bdd9cbefb7e946ec7bedfa519cbefa5e94672fa02fa51bb1e80be946ec7be97a5180007b35b5a
noncomputable def c123trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17d8cbdbf768f632f6fdd8ce5cbdbf765f625f6fdda3d897dbf76b3972f6fdda3d8efd2f7633965f6fddace5efd2f768f632f4bdd8ce5efd2f765f63bf4bddace597dbf76
noncomputable def c123trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638743748470) c123trll c123trlr
noncomputable def c123trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23d897d2efbb3972f4bbeece597d2efb5f620017bee3d88005efb5f625f4bbed7d880004838f62000120e3d8efdbf76b397bf6fdd97d8efdbf763396000120ece58005efb
noncomputable def c123trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17d8efdbefb8f63bf6fbee3d8cbdbefbb3972f6fbed7d8cbdbefbb397bf6fbeece597dbefb5f625f6fbed7d8efd2efb8f632f4bbeece5efd2efb8f63bf4bbee3d897dbefb
noncomputable def c123trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638743748347) c123trrl c123trrr
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886356950902) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3070043706) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1edfbd2f00bedfb72f6cbedefd997b25f677e94bd22fa400140018000), (unpackWindows 11 3 5 0x1d8f5cbe80168f62bec416700ceb396672c0030000), c123t⟩
theorem c123tlll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlll.values = true := by
  decide +kernel
theorem c123tllr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tllr.values = true := by
  decide +kernel
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c123tlll c123tllr (by decide +kernel) c123tlll_closed c123tllr_closed
theorem c123tlrl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlrl.values = true := by
  decide +kernel
theorem c123tlrr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlrr.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3085262937894) c123tlrl c123tlrr (by decide +kernel) c123tlrl_closed c123tlrr_closed
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975411797449) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trll.values = true := by
  decide +kernel
theorem c123trlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trlr.values = true := by
  decide +kernel
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638743748470) c123trll c123trlr (by decide +kernel) c123trll_closed c123trlr_closed
theorem c123trrl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trrl.values = true := by
  decide +kernel
theorem c123trrr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trrr.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638743748347) c123trrl c123trrr (by decide +kernel) c123trrl_closed c123trrr_closed
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886356950902) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3070043706) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 803479257
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4031c0c7c31f0300cc00c000cc0330cc
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30ccfc2ff08cfef3083c2030b0c2330b3c2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 806679257
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc3c233fbcfe03c403d00c00ccf0c7c3d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 809879257
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cf1f3c7c3100c303003300f1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefffbcfe0f0bc3e33f83fe
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 835479257
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70cc00c303003300f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bfc20f0b3c23f083ce
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 841879257
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2f008cf1f3c403dc3300f100c303003330f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce30cc3cecf38fce00380cecf08fc2ff0b0ce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 854679257
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf43f3d3fcf7f33d0ccf4f33d03cf4f03dfc3c4003d003c40030f00c000cc3c3c7f03d
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f33c3cc3033fc0cff0f33cf3bf0ce0cf3bf00efc00803c23c33bf3ce
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 857879257
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x183835e06d4000184a06d05c0063834a06d40060e0d281b500063835e06d41c38e000010147dc3800004050d7dc00000a0c0000000000c00d2460000030038e380000405000060000d014
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x184034a035b406100d780d6d00061281b5ce400065e06d73900061781b5ce4019000000d0d40d2400035c65c390000005017dc2800001404e39000000501000000003140400064a06d739
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104656719964) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x70e3800053909f70e00014e420064035e050d806100d78143638e3800053908d7dc00014e2a0064034a050d8640d0035e0260000000c51808000081b5d81a6103400d7809806100d281436
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1840d00349f836103400d77e0c640d0034a07e6103400d281f8640d0000090340d7c00037129035f0000d25e000612814390800065e050e420006178143908000081b5d862
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27011649090) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 285087044208130) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd78034a05e06d281b0035c00d20000c0000), (unpackWindows 13 3 6 0x1035f35f7000180184001907dc39c38e38e39840d190350349000180000), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104656719964) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27011649090) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 285087044208130) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 867479257
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100f40f1c3c4cf1c330ccc00c30300333ccc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe3f0bfc2f0083c2cf083fe
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 873879257
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccffefffbcfef0f8cfe0ffbc02f3c403d03c4030c0c00cc33c43c2
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 896279257
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330f08c3303c4030033003d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1024279257
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3303c4030033003d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 4928279257
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fcf0b0020f08fc203f70f100f70cc00c00cc03c70fd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1155479257
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f080ce00c40f100c000c033003d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1158679257
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f080ce03c4030033003d
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1161879257
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f0800e033803d00c00cc03c4002
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1171479257
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d003c40cf1000f400cc000c0033003cc00ccc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc3cf30cfcc0fce00f0800ce00f383033
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1174679257
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0cc200f0800ce00cc400f1000c0030c00330003d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1181079257
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc03c2003383033003c4003d000c0030c003300cc2
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1187479257
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f130300cc00c000cc0330cc
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333f080fec3f83c2030b0c2330b3c2
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1190679257
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303f8cfef3f8c3df0f40f100c00cc00f43c2
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1193879257
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f3c403df0080f100c30300330cf1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefffbcfef0f80fe33f83fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1209879257
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f080fe03c4030033003d
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 2496279257
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c20f08c3300c40f100c000c033003d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16576279257
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3303fcc3df0f40f100c00cc00f43c2
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 24256279257
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3303c4030033003d
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 205119257
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f0800e000c03d00c00cc03c4002
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 227519257
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdc3c703103c403dc330c0c033000c00c0c30c030031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3c3f80c30f0cfc200f83c2c308cc2cf080fe
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 237119257
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c300fb3c23f08c03c00b0f100f70cc00c00cc03c43c2
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4096319257
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c2030c03d00c00cc03c4002
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 4736319257
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3303cfc20f0b3c203cf0f100f70cc00c00cc03c7002
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 6567277
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe00080c20f0803100c000c03300f1
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 76967277
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3800303c403003303c2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 140967277
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c20f0800e00c40f100c000c0330002
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 204967277
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0800e03c40300330002
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 268967277
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3800303c403003303c2
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 396967277
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3800303c403003303c2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 460967277
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c20f0800e00c40f100c000c0330002
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 524967277
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0800e03c40300330002
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 588967277
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3800303c403003303c2
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 716975277
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0020f0800e03300f100c0c3000300cd
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 716983277
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0c203340020f0803103c400c00c0c30033000d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 716991277
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c200380f100c0c3003300cd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
