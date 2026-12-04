import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c0M : Machine 4 := unpackMachine4 1984304897
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0fd03083c203300c100c0c30003003d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 3264304897
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03f40c20f08001030400c00c0c30033003d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4544304897
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c20f080c100f400c00c0c3003300fd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 5824304897
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0fd03083c203300c100c0c30003003d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 8384304897
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0fd03083c203300c100c0c30003003d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 9664304897
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03f40c20f08001030400c00c0c30033003d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 10944304897
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c20f080c100f400c00c0c3003300fd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 12224304897
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0fd03083c203300c100c0c30003003d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 14784304897
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0fd03083c203300c100c0c30003003d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 16064304897
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c103330cc00c0c300030001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf08fc200cf0c203f70fd03083c2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 17344304897
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc100f70cc03070c1003300c00c303030c00cc
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c2cf08fc2030b0c203f70fd3008cc2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 21184304897
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0c200f40fd0f080cc03040f000c0c3000303c1
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 22464304897
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0fd03083c203300c100c0c30003003d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 23744304897
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0fd03083c203300c100c0c30003003d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 25024304897
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d30300cc00c0c3000330cc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03303cf0f3cf08fc2030b0c20f08033
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4864304897
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c0c203f40020f080c10f0400c00c00f0033003d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 15104304897
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0c200f40fd0f080cc03040f000c0c3000303c1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 16384304897
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c004c0103040ccc3330f000c00f00030001
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c2cf08fc2c3f40c23f0403d03f70c2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 17664304897
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf070c1c3300c1330400cc0300f000c3030c3c00cc
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300ff3c233083c23f08c0203080fd00f703dc3f70c2
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 157105037
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0300f0803ce0c3f4003d003f400c200304303c003f0f030000c03030000f003c1
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 221105037
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf380f030030800fd0c3f403c200304303c003f0f030000c03030000f0003d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 413105037
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c030f03c3c000f0f3f03ffc0303c0fcc03c303f0c0f030000c03030030c0ff30
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f380f0300f083ffd0030803ce033f400fd0c3f4003d033f000c1030f43cfd
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 477105037
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0400fc03004003c000c030303c0c0303c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03c200f3830fd00f04003d003f400c2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 605105037
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0f0f03f3c0c0f0fff0000f00c3c3fcc0fc300fcc0f030000c030300f0c0f3f0
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030000c0c0300f3800c200f080fce0f3f430fd033f40c3d00304003d003f43ffd
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 797105037
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4003d003f4f3c10030433c1fcf04c0fccc0f000fc000f000300c0c0f0300c0f3c0fc
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccc0f3330f3bc3ce0fccff3c2ccf08f3c200f0830fdcc3f400c20cf0803ce
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 861105037
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f400c1303f3c0fc000f4303ccc0f0f030000c03030000f000fc
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f33f0f380f33cfccff3c200f3833c20030803c23cf08c3ce
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1053105037
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce03ccc00c200f0803ce0c3f40cfd00f04003d003f43ffd
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1245105037
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc00304303c0fcf000fc3cfc0fff0000c030303c0c0003c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0fce03ccc0cf30030803c2003f430fd0fff403ce
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 253105037
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80fc30030800fd0c3f403c200304303c003f0f030000c03030000f0003d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 637105037
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f03f3c003f00c3c000f0303c0f0f0f3f00fcc0ff300f0c000300c0c0f0303f0c0fff0
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f0303ff803c200ff800030fff40cfd0f3f400fd000f40c3d0c3f400c2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 829105037
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400fc00304003c000c030303c0c0303c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03fe03ff800c20c3f433fd0fff403c2
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1277105037
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80ff30030800fd0c3f403c200304303c003f0f030000c03030000f0003d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 713905097
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c33030800e033803d33f403c00c3c300304002
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 742705097
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f40c20ff80c100c3c3000f003d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 745905097
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f403d3307cc1c0f703c0307c3000c303000f30c1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c330ffb3fe3ffbc3e33f8cc2030b0c2f30bcfe
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 6144305097
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0cf000c00f0c3c003c
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f4fc1c3043c1cf0403d
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf3c2030b0c20f08fc2
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 2368305097
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40c1c304cc1c0f00fc00c303000f30fc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f3c23f08c33c308cc203f70fd03083c2
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 3648305097
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c3070fc00c003c03f0001
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2c3f40c2c30b3c2
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 4928305097
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c100f70fc00c003c03f00c1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2c0080c2c30b3c2
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 6208305097
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f70c1330403d03f30fc00c003cc0f00c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cfc2c0ccc3333083c2c3f40c2c30b3c2
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 16448305097
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7c0103070c1c3f000100c003c03f3001
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f0bfc230cc3c2c3f40c2c30b3c2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 17728305097
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc304cc1f3040fcc3f003c00c3030c0f00c1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fcf08fc2ff08cc2f3080c2c3f7c02c3083c2
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1171505097
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f330cf40c100f403c00c03300cf00c2
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1174705097
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c203380c100c003c0c0403d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1181105097
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc3ce30ccf33030803d0cf433c00c003c03040ce
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1997424817
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce00f40fd00c0c3003040c2
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 3277424817
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e033803d03f400100c0c3003040c2
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4557424817
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e03380fd00080c100c0c3000f40c2
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 5837424817
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce00f40fd00c0c3003040c2
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 8397424817
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce00f40fd00c0c3003040c2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 9677424817
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e033803d03f400100c0c3003040c2
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 10957424817
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e03380fd00080c100c0c3000f40c2
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 12237424817
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c3c200380ce00f40fd00c0c3003040c2
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 14797424817
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce00f40fd00c0c3003040c2
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 16077424817
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fdc004c0100c0c3000040c1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00ccfc2c3083c2cf0800e
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 17357424817
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd000b002c30403d00c0c3003040fd
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00ccfc2c3083c2cf0800e
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 18637424817
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c20308cfdf3f70c203f70c100f7c3000c0c3003070fd
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fcc33f0ccc3fff3b3ce3f3b0ce00380ce0f38033
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21197424817
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e03083c203383c100f40f000c0c3003040fd
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 22477424817
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce00f40fd00c0c3003040c2
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 23757424817
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce00f40fd00c0c3003040c2
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 2317424817
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f0800e033803d03f40c100c00f00f040c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 15117424817
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e03083c203383c100f40f000c0c3003040fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 99824897
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c0c3030330c1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 163824897
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30403d03f400100c0c3030300c1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 227824897
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fdc3f40c100c0c3030330c1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c3083c2cf0803e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 291824897
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f40fdc3f40c100c0c3030330c1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0fe000c03e0f0b3c23f080fe
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 419824897
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c0c20f0803e030403d00c0c3030300fd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 483824897
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c303030c01
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 547824897
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c30303003d
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f80fec3fb3c2030b0c20f08fc2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 739824897
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c0c3030330c1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8fc2c3083c2cf0803e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 803824897
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c303030c01
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb3c2030b0c20f08fc2
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 867824897
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c30303003d
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300f80fec3fb3c2030b0c20f08fc2
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 931824897
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080fdc3f40c203070c100c0c30303003d
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3fb03330cc03ecf08fc2ff080fe
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1123824897
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd03070c100c0c303030cc1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf03e03fb0fecf08fc2c308cc20f0803e
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1187824897
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f40fdc3f40c100c0c3030330c1
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f80fec3f8fc233083c2cf0803e
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 99825097
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf30403dc0f40c1c304c3000c303030f0cc1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fbc0300fb03e03fb3c23f0bcc2c308cc20f0bfc2
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 163825097
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd000700100c0c3030f00c1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f80fec3f8fc2c3083c2cf0bfc2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 227825097
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c3030f003d
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f80fec3f8fc2c3083c2cf0bfc2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 291825097
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080fdc3f40c203070c100c0c3030f003d
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f8003c00c03ecf08fc2ff080fe
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 419825097
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef00c0c20f0803e030403d00c0c3030f00fd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 483825097
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0303083c200f803d30f4c3c00c0c3003040fd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 803825097
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c3030f3c01
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03e03fb0fecf08fc2030b0c20f0bfc2
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 867825097
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c3030f003d
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03e03fb0fecf08fc2030b0c20f0bfc2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 931825097
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0cc0c20f0803e030403d00c0c3030f00fd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1187825097
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303f83c200f8cfe03f40c100f4c3c00c0c30f0f00c2
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 429425197
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c03e0cf8f030cf40c100f403c00c03300cf00c2
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 3309424817
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f3fe30cf03e330803e0ff80c2c0f4cfdc304030f0c00c100f70c2
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 4589424817
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccccf0ff803ec0fb3fe030803d33f40c100c3c30c3070c2
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 5869424817
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3083c2c3f4cfd030b0c100f7c3000c0c3003040fd
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccfc0ccc33c03c3fecff80fe3f0803ec3f8033
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 12269424817
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c0f3f00fcc0ff303c3c0fc300ccc0f030000c030300f0c0f330
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc200f083cfd0cff43ffd003f430fd00304003d030f40cfd
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3033030cc3c3300ff80ffe030f800fe033f80033
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3f0f0c33c3ccf00c3c330f0c03c0c0f0f03c0f0f
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 16109424817
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f40c200f7c3d33f7c01030400100c3c30c0070c1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30cfc3f0ffb3fe00f8cfef3f8ffe
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 17389424817
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffffe0ff8ffe30cc03ef3f40c200f4030f0c00c133f7c3e
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 18669424817
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333ffbffef0cc03ef3f40c200f4030f0c00c133f43fe
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 22509424817
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cc0c233f43fd00f4030f0c00c103f43c2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 23789424817
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff8c3300f4cfd00c3c3003040c2
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1069424937
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330cf40c100f40cc00c03300f300c2
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1069424957
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c00cc0c0403d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1069424977
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 2413424817
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03d03f70fdc304cc100c3030030403d
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c333f0803e33083c2cf0b03e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 8941424817
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f833d03080c100c033000f433e
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 4547984817
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 4551184817
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 4554384817
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 4557584817
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 4563984817
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 4567184817
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 4570384817
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 4573584817
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc0fd00080c100c0c3000f40c2
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 4579984817
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc0fd00080c100c0c3000f40c2
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 4583184817
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fdc004c0100c0c3000040c1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c033003c0cfcf08fc2030b0c20f0803e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 4586384817
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0fd0008c02c30403d00c0c3003040fd
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033c03e0f0b3c23f08033
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 4589584817
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2c3f4cfd000b0c100f7c3000c0c3003040fd
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33cccf30cc00f033c3fecff803ecf08fc2c0f8033
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 4595984817
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00f80c20f0803303f43c100f40f000c0c300304002
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 4599184817
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc0fd00080c100c0c3000f40c2
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 4602384817
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc0fd00080c100c0c3000f40c2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 4867984817
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f40c100c00f00f04002
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 4899984817
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00f80c20f0803303f43c100f40f000c0c300304002
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 5824784817
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f00f40fd00c0c3003040c2
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 10944784837
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302c008c02c3f703d03f400233040c1c304c3000c3030303003d
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfc3cf03303cc00f3f083c2cf0b0c23c080c23308033
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 10944784857
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c0b0fd00f40fd000b0010304c0c00c0c3000070c1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003f3c23f0b0c23c080c20f08033
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 10944784877
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c3f4002c00b0c100f4c0c00c0c3003040fd
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0f3c3cc00fcf08fc2030b0c20f08033
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 10944784897
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c3f4002c00b0c100f4c0c00c0c3003040fd
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003cfc200cc3c2030b0c2cf0b033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 10944785057
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008302c3f403d03f40020307001f004c3c00c0c3000070c1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc3cc03303cc00f3f083c2cf080c23c0bf02c30bfc2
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
noncomputable def c123M : Machine 4 := unpackMachine4 10944785077
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02f008002c00830203f70c100f4c3c00c0c3003070fd
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0f3c0cc0f3003cfc2ff083c2030b0c2cf08033
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 14080784837
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4cc100f703d30300c100c303030c30c1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff0f0b3c2030b0c23308fc2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 14080784857
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f400100c0c303033001
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff3c2030b0c20f08fc2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 14144784877
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f40fdc3f40c100c0c3030330c1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08003
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14208784877
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30403d03f400100c0c3030300c1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 14272784877
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fdc3f40c100c0c3030330c1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 14336784877
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f40fdc3f40c100c0c3030330c1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08003
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 14464784877
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cc100f703d30300c100c303030c30c1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc00300ff03f0f0b3c2030b0c23308fc2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 14528784877
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd000700100c0c3030300c1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 14592784877
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fdc3f40c100c0c3030330c1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff000c03f03ff3c2030b0c20f08fc2
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 14656784877
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f700203070c100c0c30303003d
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff000f0030f0b3c23f08c03
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 14784784877
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f40fdc3f40c100c0c3030330c1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 14848784877
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c303030c01
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03300fc0ff0f0b3c2c0080c2c308fc2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 14912784877
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080fdc3f700203070c100c0c30303003d
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf08033
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 14976784877
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f700203070c100c0c30303003d
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3300fc0ffff080330f0b3c23f08c33
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15104784877
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c1c3c0c0c00c0c3003c00c1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc200cc03fc3083c2c3f7002030b3c2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15168784877
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f40fdc3f40c100c0c3030330c1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 15232784877
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f40fdc3f40c100c0c3030330c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf08033
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 14144784897
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c0c3030330c1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf0b003
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 14208784897
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30403d03f400100c0c3030300c1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf0b003
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14272784897
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200f40fdc3f40c100c0c3030330c1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf08003
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 14336784897
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f40fdc3f40c100c0c3030330c1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fc0030f0b3c23f0b003
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14464784897
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0b003030403d00c0c3030300fd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14528784897
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c303030c01
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03ff3c2030b0c20f08fc2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14592784897
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03083c2c00c03d03f4c0c00c0c300304c02
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 14656784897
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f0b003300c03d03f4c0c00c0c3003040c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 14784784897
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c0c3030330c1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf0b033
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 14848784897
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c303030c01
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03ff3c2030b0c20f08fc2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 14912784897
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fdc3f40c100c0c3030330c1
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcfc2c3083c2cf0b033
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 14976784897
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080fdc3f40c203070c100c0c30303003d
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cc03f03ff033cf08fc2ff08c33
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 15104784897
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fdc30403d03f4ccc3f30cf000c0c3030300c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcfc2c0cc3c2030b0c2cf0803f
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 15168784897
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd03070c100c0c303030cc1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f0b033
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 15232784897
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200f40fdc3f40c100c0c3030330c1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233083c2cf0b033
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 15296784897
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30803d03f70fd33300c100c0c3030330c1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33cc03fcf08fc2c0cf03f
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14080785057
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c3030f3c01
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0803f03ff3c2030b0c20f08fc2
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14144785077
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0200f40fdc3f40c100c0c3030f30c1
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14208785077
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803d03f70fd00040c100c0c3030f30c1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14272785077
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f400203070c100c0c3030f003d
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ff3f0bfc2c3083c2cf08003
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 14336785077
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f7c0203070c100c0c3030f003d
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fffc20f0b3c23f08003
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14528785077
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7c0103070c1000700100c0c3030f0c01
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffc2c00c03f0f0b3c2f0080c2c308fc2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14592785077
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc3c2f0080c2c00c03d03f4c3c00c0c300304c02
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14784785077
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0200f40fdc3f40c100c0c3030f30c1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf0bfc2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14848785077
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403d000700100c0c3030f0c01
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ffcf08fc2030b0c20f0bfc2
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14912785077
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c0203070c100c0c3030f003d
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf0bfc2
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14976785077
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f7c0203070c100c0c3030f003d
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3300fc0ffff0b0330f0b3c23f08c33
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15168785077
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f7c0200f703d03f70c13304c3c00c0c300307cc1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cc03fc0ff3c23f0bcc2c308cc20f0bfc2
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15232785077
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f7c0203070c100c0c3030f003d
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f0bfc2f3083c2cf0b033
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 14144785097
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf30403dc0f40c1c304c3000c303030f0cc1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03fc0ff3c23f0bcc2c308cc20f0bfc2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 14208785097
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd000700100c0c3030f00c1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 14272785097
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400203070c100c0c3030f003d
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc0300fc0ff3f0bfc2c3083c2cf08003
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 14336785097
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080fdc3f40c203070c100c0c3030f003d
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00c03f03fc003cf08fc2ff0b003
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 14464785097
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0bc03030403d00c0c3030f00fd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 14848785097
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d000700100c0c3030f3c01
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3300fc0ffcf08fc2030b0c20f0bfc2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 14912785097
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c0203070c100c0c3030f003d
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3300fc0ff3f0bfc2c3083c2cf0b033
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 14976785097
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0bc33030403d00c0c3030f00fd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 15296785097
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff00fc3c2f0cc0ff03f40c100f4c3c00c0c30f0f00c2
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 17027984817
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd300803dc0f40fd03070c100c303030c0cc1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff00300ff03fcf08fc2c308cc20f08c0e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 17053584817
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c0ec00c0fd30080c100c0c3000f40c2
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 17085584817
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c3ec00c0fd30080c100c0c3000f40c2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 17347984817
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd300803dc0f40fd03070c100c303030c0cc1
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03fcf08fc2c308cc20f08c0e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 17351184817
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d03f70fdc0040c100c0c3000070c1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf08c0e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 17354384817
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0fdc008c02c30403d00c0c3003040fd
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcc0e0f0b3c23f08033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 17357584817
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0c100c0c30030403d
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc0e0f0b3c23f0b033
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 17367184817
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f4c02c30403d00c0c30030703d
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f08c0e33083c2cf0b033
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 17370384817
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02030b0fd000b002c30403d00c0c3003040fd
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033c0cc03f003b00e0f0b3c23f08c0e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 17373584817
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0c100c0c30030403d
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcc0e0f0b3c23f0b033
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 17383184817
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd300b0c100f40fdc007c0100c0c3000040c1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff3f0bfc2c3083c2cf08c3e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 17386384817
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0fd300bc02c30403d00c0c3003040fd
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fffc20f0b3c23f08c3e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 17389584817
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c23008cfdf3f40c203f70c100f7c3000c0c3003070fd
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffc3300ff0fffffb3fe3ffbc3eff08c3e0ffb033
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 17399184817
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0c100c0c30030403d
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b033
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 17402384817
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b0fd30080c2c30403d00c0c3003040fd
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fc0fecf08fc230fb0fe
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 17405584817
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0c100c0c30030403d
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b033
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 17693584817
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b0c230080c2330803d0ff40c100c0cf0c3073fd
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fcfce3038ccec0cc33f
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 17709584817
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fe003080fc20c008f3fdfcff7f00200ff400c1000f4f0f0000c030f0fc3c033fd
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf03ffc0fc33fff00cffffe300cc3ffefc3f80ffe3fff8003f
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 17725584817
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff3ff8c3e33fb03303083fd30080c100c0cf000f43c2
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 18304785137
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d03043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc0300fc3c20ff40c2300fc3f
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 18304785197
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030cc033c0ccc30cf40c100f403c00c03300cf00c2
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 18631184817
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3083c233f7cfd030803d03f40c100c3c30c3070fd
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cc03f30fcfceff383ce3f0bfc2cf38c33
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 18634384817
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c20008cfdf3f40c203f70c100f7c3000c0c3003070fd
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff0cc03330cc03f3f383cecf380ceff0800ec33bfce
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 18637584817
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c233f7cfd030b0c100c3c30030403d
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf38fceff3bc33
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 18663184817
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03083fe30cc03d00c3c300304cfd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 18666384817
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c2f008cfdf3f40c203f70c100f7c3000c0c3003070fd
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff0cf03330cc03f3ff83fecff8cfeff0bc3ef3fbffe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 18669584817
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc33fff8c3300fc3fef3f40c200f4030f0c00c133f4ffe
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 18679184817
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc20f08ffdf3f43fdfff403d03f40c100c3c300f04cfd
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 18682384817
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff80c20f083fe00f4cfd00c3c300307cfd
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 18944784937
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff30cf40c100f40cc00c03300f300c2
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 18944784957
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0c100c00cc0c0403d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 18944784997
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cc3fd00f433d03f40c2
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c211M : Machine 4 := unpackMachine4 18944785137
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd0ff43c1fff00c100f7cfc0ff00fc00c03f033f0ffc
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc330f08c3300fc0ff
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 18944785197
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c200f40fd0ff7cfc03040fc00c03f033f03c1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc3f300fc0ff
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 19091984817
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff3033833d03080c100c033000f43ce
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 25024784897
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c2c3f403d03f40c20304cccf330c0c00c0c30f0330c1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fcff3ffcf03f0fcccf3f3cc0f3ff0b033c3cf3f3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1537584817
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c300f403003040c2
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4097584817
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000c303030c00200c00c100f40c2
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 14337584837
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33300c30300cc33c0ff000c303030c000c
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd330403dc0f40c10f333cc3f330c1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f3c23f08303c308cc20ff73fd03083c2
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cff33f03ff3c3030f0c30f0c03f
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14337584857
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4ccc3f30ff000c0c3033c0c0c
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d03070c100f40fd
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3c2c308cc20f08fc2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03fc03fc30c3c3cf0c33f
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14337584877
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc3c20000c03c20030b00c2c0f0b00fd000f400fd0030400300c0c0300cc0304c002
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc003f003ff03c3c030c03c330f0c3f03c3c0ccf0330c0c300300c0f030303c0c00c3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14337584897
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13330fcc0304ff000c0c3033c0c0c
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0c20f0b3fd03f70fd0ff40c2
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c3c30f303000f0030c0cf03
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 14337585057
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f0b00c200f0b00fd000f400fd0030800c1f0004f0010000400300c0c0303cc000700c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ffc0f0f00c300f0fc3c33fc0f0f03f3c0fc30300c0f030303c0c00c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 14337585097
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c0003c000f03c2c030803c2f0f0b00fd000f400fd0030400300c0c0303cc030400c2
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ffc0f0f00c300f0fc3c33fc0f0f03f3c0fc30300c0f030303c0c00c3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 15617584817
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0f0c20c0cf0300f40c1c30700100c000130040c2
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 16897584817
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030cc0200c00c100f40c2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 5908784817
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c33303cccc23cf40c2033833dc0f4c3d33040300cc00c100f733d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 5940784817
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc0f4c3d03f43c13f040c100c03f0330403d
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc30f0ff833303cc3c23f080c2cff4ffd33080fe
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8449584817
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3f33d0308cc200f703d00c00c1330433d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 9729584817
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0c20cf733d3308cc100f430100c0001030703d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 11009584817
noncomputable def c229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f278011931026400022b4004800b9314c9e00464c4004c59491900000000600000000320100080001634004d194919
noncomputable def c229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cad16524c6d27c5949314cad16524c5327c5949314cac00464c5f2b0011931b4ac00464c5f27c594931
noncomputable def c229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3102979725617) c229tlll c229tllr
noncomputable def c229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a40002316d2b519493193e4000231532b51949314c9f46524c5f27d194931b49f46524c5f2b5194931
noncomputable def c229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d848000459430200014650c0a4f9328cb5193e408b2d46569022cb510264ca32d46569328cb51
noncomputable def c229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41072905041) c229tlrl c229tlrr
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103992138033) c229tll c229tlr
noncomputable def c229trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f27c59464ab4ac0045928004c59464a4c9f165192932b001164a4c9e0045929f27801164ab49e0045929f2b001164a
noncomputable def c229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cad4651929f27d19464ab49f4651928004d19464a4cad1651929f2b459464ab4ad1651929327d19464a
noncomputable def c229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103052613194) c229trll c229trlr
noncomputable def c229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a408b28fc099022ca3f93e408b28fc000022ca27b4ad46519280003286483000005b120c000328ca27
noncomputable def c229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a4ca31f6c099328c7db93e4ca31f6e4f9022c7db93e4ca328fe569328ca3f026408b1f6e569022c7db
noncomputable def c229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41123629631) c229trrl c229trrr
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141932045898) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208030794) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146522ca0011651808b00058000), (unpackWindows 11 3 5 0x16959f2b265695a527c80995a4f7c9e993c0048000), c229t⟩
theorem c229tlll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlll.values = true := by
  decide +kernel
theorem c229tllr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tllr.values = true := by
  decide +kernel
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3102979725617) c229tlll c229tllr (by decide +kernel) c229tlll_closed c229tllr_closed
theorem c229tlrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrl.values = true := by
  decide +kernel
theorem c229tlrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrr.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41072905041) c229tlrl c229tlrr (by decide +kernel) c229tlrl_closed c229tlrr_closed
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103992138033) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trll.values = true := by
  decide +kernel
theorem c229trlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trlr.values = true := by
  decide +kernel
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103052613194) c229trll c229trlr (by decide +kernel) c229trll_closed c229trlr_closed
theorem c229trrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrl.values = true := by
  decide +kernel
theorem c229trrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrr.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41123629631) c229trrl c229trrr (by decide +kernel) c229trrl_closed c229trrr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141932045898) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208030794) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 14849584817
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4fc100f40c100c0cf03fc0cc1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc20ccccc20ff73fd03083c2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21249584817
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf403dc0f433d33043c100c00f00304fc1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f08fc20ccc0c2c3f43fdcff4cc2
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22529584817
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff33d0308cc200f703d00c00c1330433d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 23809584817
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff33d0308cc200f703d00c00c1330433d
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 25108784817
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33303cccc23cf40c2033833dc0f4c3d33040300cc00c100f733d
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 25140784817
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3dc0f4c3d0cf43c13f040c100c03f0330403d
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30cfcfc203f83330308cc2c3f43fdcff43c2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 5956784817
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc30f3308c0e0ccc03dc0f40c100c303033040c2
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 18756784817
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30803dc0f4cc100c30300307cc1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f30bc0e0ccfcf3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 25156784817
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf4cc13f0403dc3c33f000c3030ccc00c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf0e0ccc0f33308fc2c3f73fd0308c0e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 4737584817
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc330ccccf3c0080c200c00c100f4c33
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 8577584837
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cc100f4c0c00c3030ccc00c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f0c3c333ccf40c23308cf3
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8577584857
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c30400100c0c0cf033001
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c308333cccff33
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8577584937
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f030833333cc0c100c000c303003d
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8577584957
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc03d00c0c0c03040c2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8577584997
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccccf3003c03d00c0c0c03040c2
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 8577585057
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c30400100c0c3cf0f3001
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c308333cccff33
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8577585077
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccf30308333003c03d3008c3c00c003c0307c02
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 8577585137
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c100f433d3cf00fc00c03f030f00c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf303083c20cccff3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 8577585157
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0c20cf40fd030403030f0f3c00f43c2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 8577585197
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf0ccccf3f03c03d0cf4c3c00c033003040c2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 9876784817
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f033833333ccc3d0cf40c100c033000f40c2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 9908784817
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d3cf40fd0f0403d00c03f00304c3d
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f080fe0cccff3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 14987184817
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3383ce00380c2c3080cef3f403d33f40c100c3c30c304002
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff33ccccf3333ccc33f0cc0333f3bfcec0cc333
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 14999984817
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd000f40f3d3c3f7fff0000c3f030fcfc000c1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3cf33c0fc03330330833ce0ff3830f3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 15015984817
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffffe0ff8ffe0ccccfdf3f40c100c3c3000f40c2
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 15019184817
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3f7c02030803d00c3c300304cfd
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf330ffffef3f83fe3ff8333
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 16257584817
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccc0c2c30403df004030000700103070c2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 17537584817
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccccf330ffc0200c00c100f40c2
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 21377584837
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccc0c2c30403df330030c030ccc03070c2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 21377584857
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff733dc0f433d03f40c10f04ccc00c00f03f3003d
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc33ffcfc33333cc3c20308cc23f08ff3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 21377584897
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2030403d0ff4ccc00c0cf03fc0fcc
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f0ccccf33fcfc3f
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 21377584937
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc0c20ccccf3030403d00c030c333033d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 21377584957
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33333cfc3f00f433d00c0ccc03040c2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21377584997
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d0cf40fd3f300c100c00f033303c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff30f0833333cfc3f
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 21377585137
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43fc00c03f033f0ffc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf303083c20cccff3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21377585157
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f030803d0ff4ffc00c0cfc03043c2
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21377585197
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0403d03f4ffc00c03f033f00c1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcff30f0833333cfc3f
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22676784817
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c233f4ffd00f40300cc00c10cf43ce
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 22708784817
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff43c100c03f0030403d
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30f083fe0cccff3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 78704877
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 142704877
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d3333ccc00c0c303030001
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 206704877
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 270704877
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 398704877
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038003cfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 462704877
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c13333ccc00c0c303030001
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 526704877
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 718704877
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 782704877
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f700130040c13333ccc00c0c303030001
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 910704877
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf00e00ccc33cfc8ff203cb0f20fcbff2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1038704877
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c0c33300f000c0c30c3c3ccc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033cfc8ff2ffc80f2c3cb0fd00f40fdc0c83f2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1102704877
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1166704877
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 94704877
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00fff2cfc8ff2c038cf2f3c80f2c3f7032c3c83f2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 158704877
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f700103070c13333ccc00c0c303030001
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f2c0c80f2c3c8ff2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 222704877
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ffcb00e300f3f203cb0f20fc8ff2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 286704877
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb0c100f40fd3333ccc00c0c3030300c1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc033fcbff2c3c83f2cfcb00e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 414704877
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdf3300c1c304c0cf03000c00c0c30c030ccc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00cff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 478704877
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4030100304f0cc000c330300c0300c01
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c00ce3c00c33f2303f4c032003cbc00e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 798704877
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c13333ccc00c0c303030001
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 926704877
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffcb00e30cf3f203cb0f20fc8ff2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1054704877
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d003f4f0cc0030403c10c03000cc000c33030003c030cc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cfc00e000cc30330cfc8000e300c800f200fc8c00e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1118704877
noncomputable def c291tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c291tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33330cc3c3303ccc0fc333f0ccf030330cccc3030cc
noncomputable def c291tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c291tlll c291tllr
noncomputable def c291tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4003d030f4033d3ff3000c1ccf30f3cccff300cc1
noncomputable def c291tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cb3cfd30ff4cffd033f4ccfd303f430fdcc3f43cfd
noncomputable def c291tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c291tlrl c291tlrr
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c291tll c291tlr
noncomputable def c291trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc803f230fc833f2303c80cf230cc8cf32003c8ccf2
noncomputable def c291trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c38c30ef0c38cf0ef0038cc0e0ffcb3ff23003bcc0e
noncomputable def c291trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c291trll c291trlr
noncomputable def c291trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cccfcef3f38303300f38c3cef0338cccef333bc3ce
noncomputable def c291trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccc0f330fccf3f330cccf33330f0cf3c333f0ccf333
noncomputable def c291trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c291trrl c291trrr
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c291t⟩
theorem c291tlll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlll.values = true := by
  decide +kernel
theorem c291tllr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tllr.values = true := by
  decide +kernel
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c291tlll c291tllr (by decide +kernel) c291tlll_closed c291tllr_closed
theorem c291tlrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrl.values = true := by
  decide +kernel
theorem c291tlrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrr.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c291tlrl c291tlrr (by decide +kernel) c291tlrl_closed c291tlrr_closed
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trll.values = true := by
  decide +kernel
theorem c291trlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trlr.values = true := by
  decide +kernel
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c291trll c291trlr (by decide +kernel) c291trll_closed c291trlr_closed
theorem c291trrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrl.values = true := by
  decide +kernel
theorem c291trrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrr.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c291trrl c291trrr (by decide +kernel) c291trrl_closed c291trrr_closed
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 110704877
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03cfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 174704877
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c13333ccc00c0c303030001
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 238704877
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 302704877
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e000f003cfc8ff203cb0f20fcbff2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 430704877
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ccc03070c1c030c0c00c0c300030ccc
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ec3c83f200cb03203cb3f2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 494704877
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40c1c30403df030ccc00c0c303033ccc
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 558704877
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ffc803ec0fb3f203cb0f20fc8ff2
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 814704877
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c13333ccc00c0c303030001
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 942704877
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffcb03e30cf3f203cb0f20fc8ff2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1070704877
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ccc03070c103330cc00c0c303030ccc
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff200fb03e0fcb3f2c0c80f2c3c8ff2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 1134704877
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 126704877
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403d3030ccc00c0c30c033ccc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fff2c0f8cc30fcb3f2c0c80f2c3c8ff2
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 190704877
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc30403dc0f4cccf330c0c00c0c30f0300c1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ef3c83f203cb0f233cb3f2
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 254704877
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ffcb03e330f3f203cb0f20fc8ff2
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 446704877
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403d3333ccc030730c3c30c0c00c0c300c33f0c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 510704877
noncomputable def c307tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x237233c00000d4643cf523000350717004d48c000d41c5c0004cf000003519000004c00000142c0000000000000c0004d41c0000003007237070000000c0148dc8c000001c34
noncomputable def c307tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x133d48c035065c6c0133cf4196d0519000133d065b414643cf52300d41971b0f3cf3d065b414644cf3cf3505d0519004cf3cd417414640000133505d0519133cf3d065b41464
noncomputable def c307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1098020472063530084) c307tlll c307tllr
noncomputable def c307tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10d4174194d00000435065b808400004c000d4193d52372300035064f400135000000d91d0000000000031004000001065b204010000040000002c3637237000000d91d
noncomputable def c307tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x4d40000001c0804cf51065b4198d0004d44196d06634f3cf51065b4198d3cf3d43505d0663533cf50d4174198d0133d43505d0663533cf51065b4198d
noncomputable def c307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 79165726809965) c307tlrl c307tlrr
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 75592314016892) c307tll c307tlr
noncomputable def c307trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x135003505e3424d48dc00000d8d08f3cf5003505e3424cf3d400d4178d0800000105d0653120133d40000003439c8cf50000000d0e00000000000b4c48f52370000036342
noncomputable def c307trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xf3cf3d96d064f524cf3cf4174193d4804cf3d05d064f520004cf4174193d4800004c000364f524cf3d435065b8d0804cf50d4196e34200000000d4196d38f3cf3d05d064f52
noncomputable def c307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1098021846455345986) c307trll c307trlr
noncomputable def c307trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1352370035065b8e5237230000d93dc8000010d4197d3823d48dc00d4196e38011350000d417660133cf65b4193d4800133d96d064f5200001365b4193d48f52370000d41766
noncomputable def c307trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1352335065b41ccf3d48cd4196d0734cf52335065b41ccf3d48c03505d0730004cf00000d414e37233c00003505300011300d417414d33d48c03505d073
noncomputable def c307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 56934975491) c307trrl c307trrr
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1386250900485853010) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2554164411812022018) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x35065b00d41900d4174196d03505d000035000000d000003000000), (unpackWindows 20 4 6 0x5237230135234cf5233cf5238dc8dc4d48dc3d48dc0004d40133d44cf3d43cf3d40001130000138dc8cf0004cf0133cf4cf3cf3cf3cf000004000000), c307t⟩
theorem c307tlll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlll.values = true := by
  decide +kernel
theorem c307tllr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tllr.values = true := by
  decide +kernel
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1098020472063530084) c307tlll c307tllr (by decide +kernel) c307tlll_closed c307tllr_closed
theorem c307tlrl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlrl.values = true := by
  decide +kernel
theorem c307tlrr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlrr.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 79165726809965) c307tlrl c307tlrr (by decide +kernel) c307tlrl_closed c307tlrr_closed
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 75592314016892) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trll.values = true := by
  decide +kernel
theorem c307trlr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trlr.values = true := by
  decide +kernel
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1098021846455345986) c307trll c307trlr (by decide +kernel) c307trll_closed c307trlr_closed
theorem c307trrl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trrl.values = true := by
  decide +kernel
theorem c307trrr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trrr.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 56934975491) c307trrl c307trrr (by decide +kernel) c307trrl_closed c307trrr_closed
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1386250900485853010) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 3) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2554164411812022018) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 766704877
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfff2c0f8cf30fcb3f2c0c80f2c3c8ff2
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1086704877
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff40ffd000f400c103f04c0fd03f30f0cc0cf300ff0000c330300c0303fcc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffccf0f303ff8cffe0cfccc0fe00ff80ff2003c833f2f00f8c3fe
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1150704877
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd03ff4c0fd03f04003d00ff433cc0ff30300c000c330303c33000c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333ff8f0f30cfccc0fe30ff80ff2003c833f2f00f80ffe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1473904897
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 2753904897
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d3333ccc00c0c303030001
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 4033904897
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 5313904897
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8003c00f3f203cb0f20fc8ff2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 9153904897
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013333ccc00c0c303030001
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f203f70fd00c83f2
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 11713904897
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb0c100f40fd3333ccc00c0c3030300c1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f003300fc03cfc8ff203cb0f20fcbff2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 14273904897
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 15553904897
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f700130040c13333ccc00c0c303030001
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb003c3c83f2c3f403203cb3f2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 18113904897
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c00cc030fcb3f2c0c80f2c3c8ff2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21953904897
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc304cc1f304cccf330c0c00c0c30f0300c1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fcfc8ff2ffc8cf2f3c80f2c3f4032c3c83f2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23233904897
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb003f3c83f203cb0f233cb3f2
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1665904897
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf7003d30307f0cc00307c0c10c330300ccc0303030000c30030cc0c0f0cc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff3f2ccfc8f3f23000fc0f200fc800f2303f7c0fd303c833f2
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 2945904897
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fd000f400fd003040001c000700c13c33030cccc3333030000c030300c033f0cc
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00ffcfcb33f23cfc8c003f0fcb03f230fcb00f2f03f400f200fc833f2
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 4225904897
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f4c0fd000f400c1c030400fd3c33030cccc3333030000c030300c033f0cc
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00ffcfcb33f23cfc8c003f0fcb03f230fcb00f2c00c800f200fc833f2
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8065904897
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03c0fd03c83f233300c100c0c30303003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 9345904897
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x1cc330f0ccfc330300c000c03030cc0c030cc
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0307f00100307300130007c0010c004f001
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb00f200fcbc0fd003f700fd303f400f2
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003cf3f2f0fc833f2ccfcbf3f2
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 11905904897
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000c0f20fcb00300f4ccc030400c00c0c3030300fd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 14465904897
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7f0cc00304003d0c03030cc000c03030cc0c0f0cc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffcfc8c003300fc33f2f03f400f200fc8f3f2
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 15745904897
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f700c1000f73001c0004c00100307f0cccc330f0cc0c03000300c0c330300c3300001
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f3000cc03f3cfc833f2ccfcbf3f230fc803f2c0fc800f2303f7c0fdc03cbc3f2
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c330M : Machine 4 := unpackMachine4 20865904897
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30ff000c0c3033c0c0c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f203f43fd03cb003
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 24705904897
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c33300c13cc0c0c00c0c300cc030c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c3330f03fc00f30303f40f20fc80c3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 533104897
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300c1fcc3cf000c3c300cc3ff0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33cc80f233f4ffd30c83ce
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 552304897
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3203c83fe030403d00c3c303030cfd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 555504897
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40c100c3c30303003d
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefffbcfe03cbc3e33f83fe
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4417904897
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03200f40fdc3f7ccc0304c0c00c0c3033330c1
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03fff2c00f3f2c3c83f23fc8c03
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 8257904897
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c03d00c0c0c03040f2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 9537904897
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0c100c0c0c000403d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 14657904897
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f7f0cc00304003d0c03030cc000c03030cc0c0f0cc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc3003000fcc03f3cfcbf3f2003c803f20cfc8c003
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21057904897
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc03043c13fc0c0c00c00f033c0ccc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0030ff40f20fc8c03
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 22337904897
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c03d00c0c0c03040f2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 23617904897
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c03d00c0c0c03040f2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1985904897
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f203cb0f20fc8ff2
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 3265904897
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00040c1c304ccc00c0c303033ccc
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f2c3f40f2c3cb3f2
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4545904897
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f200c80f2c3cb3f2
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 5825904897
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8033c0cf3f203cb0f20fc8ff2
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 9665904897
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013333ccc00c0c303030001
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb033c3c83f203f70fd03cb3f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 14785904897
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f203cb0f20fc8ff2
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 16065904897
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c13333ccc00c0c303030001
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb033c3c83f203f70fd03cb3f2
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 22465904897
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc304cc1f304cccf330c0c00c0c30f0300c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff233cbcf2c3f40f2c3c83f2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 23745904897
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb033f3c83f203cb0f233cb3f2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 25025904897
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03333cfcf3cfc8ff203cb0f20fcbff2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 872304897
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec0cf0f230c80f20ffb0c100f4c0c00c3c300304cfd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 875504897
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203070c100c3c30303003d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfec3cbc3e33f83fe
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 2305904897
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccccf3030cc0c033300ccc33030f0cc3c000f0000c30030c03c3000c
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f400fd30f07c3c1000f7c0c100f0700c1fcf3000c13030703c1
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2f03c803f2c0fc800f2c03c8c3fd00ff703fdf0ff4c0f2
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf000ccc0333003f3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 3585904897
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f403fdfcf3000c1000f7300c0cf3330f0000c030f00c030f3cc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3ffcbfff2300cc0ff20ffc8c0f2f0ff400f2f03cb3ff2
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 6145904897
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cc0cf3333cc3c33030cccc333f0cccc3c3c0f00c3c300f0000c000f0303c0300c
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f4c0fd000f4f3c1fcf0400fd0cf04c3c1f0f0403c10030700c1c0f0733c1
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff23cfcbf3f20cfc8c3f2f0fcb33f200fc800f2c03c8c3fd00ff703fdf0ff703f2
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3003cc033c003fc00f000ccfff2fffc83ff233fcbcff2cffcb0033
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 8705904897
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d3330fcc0304ff03030f3000c0c3033c0f0c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3330ff40f20fcb0f3
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 9985904897
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c100304c0c13cc043301ccc07f3013cf33300c0cf3330f0000c030f00c033f3cc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cf300ccc0cf3ffc83ff2cffcbfff2f03c800f2303c8c3fdc00f403fdf0ff40ff2
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 12545904897
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd0cf40fd0f04fcc030403d0330c0c3c30cf000c00f03fc0ccc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30fc3cf3333ccf0330fc803330cf3f3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15105904897
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d00ff4f3ccfcf3000c10c033300c000c030f0cc3c033cc
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fffff2300ccc0ff0ffcb3ff2f0ff400f203fc8fff2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 18945904897
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330c0ccf033030cc0c03000cc000c030f0cc3c300cc
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd000f403fdc0ff400c1ccf30f3ccfcf3300c1
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc83ff2cffc8fff2c3fc8cff2003cb00f203fcbcff2
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300ff303f303fc003f0c0cf30333c0cf003f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 21505904897
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd03cb0330304ccc3f30ff000c0cf0303003d
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 25345904897
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f4fcc03043c13030ccc00c0cf00fc03cc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f303c83f2c0ccff3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8897904897
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf30cf40c100f4c0c00c03303c300f2
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 10177904897
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c073010304001c004ccc00c0c0c3f30c01
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f00fc0cccf3c33f0f20fc83fd00f40fd03cb3f2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15297904897
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200f40fdc3f7ccc0304c0c00c0c3033330c1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffc0cccf3cfc8ff2ffcbcf3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21697904897
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc03043c13fc0c0c00c0cf00fc0ccc
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0330ff40f20fc8cf3
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 206704977
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c300380f20fc830e03f40c100f4c0c00c0c303330032
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 238704977
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fd00f40fdc0cbccc0304c0c00c0c3033330c1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3e300f03e0cfbff2cfc8ff200fb33e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16661104997
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f38c320cf4cfd3ff4f32
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 16693104997
noncomputable def c371tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4e6b00003744dce6b0000030c0000d000007240000d00e397240000000e3918000000000001800026b000001809ce6b000001809ce6b0000030c
noncomputable def c371tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6e7300e39b4c9ce7300e39b4cdce7300e39b4c0027300e39b4c9ee6b00003744dee6b000037440001300e39b4c04e7300e39b4c
noncomputable def c371tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 121405840570180) c371tllll c371tlllr
noncomputable def c371tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef7300e39b4c06f7300e39b4c9ef7300e39b4c9cf7300e39b4cdee7300e39b4c0037300e39b4c04f7300e39b4cdcf7300e39b4c
noncomputable def c371tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x32019ef6b00071a64def6b00071a64dcf6b00071a640036b00071a6404f6b00071a649cf6b00071a6406f6b00071a64
noncomputable def c371tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2658585221732) c371tllrl c371tllrr
noncomputable def c371tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2795452493962060) c371tlll c371tllr
noncomputable def c371tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9ce730000059adce73000038ad0000000009692000001c72969204e73000038ad000040000048d0000400e3948d00013000038ad9ce73000038ad
noncomputable def c371tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x27300071cce0001300e395ba0000000071cce9ee73000035ba00013000005ba04e73000035ba06e73000035badee73000035ba
noncomputable def c371tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3886168013800858) c371tlrll c371tlrlr
noncomputable def c371tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4f73000715d200273000715d200373000715d29ee7300071cce9ce7300071ccedce7300071cce06e7300071ccedee7300071cce
noncomputable def c371tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9ce7b00e395da0027b00e395da04e7b00e395dadef73000715d2dcf73000715d206f73000715d29ef73000715d20001b00e395da
noncomputable def c371tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2761367619048914) c371tlrrl c371tlrrr
noncomputable def c371tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86255828671694) c371tlrl c371tlrr
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 477245953) c371tll c371tlr
noncomputable def c371trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9ef7b00e395da9cf7b00e395dadcf7b00e395da06f7b00e395da0037b00e395da06e7b00e395da9ee7b00e395dadee7b00e395da04f7b00e395da
noncomputable def c371trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3730006e9afdee73000069af002730006e9af06e73000069af04e73000069af9ce73000069afdce73000069af9ee73000069af
noncomputable def c371trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3922486272169434) c371trlll c371trllr
noncomputable def c371trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x27b00e349af0001300e349af0001b00e349af9ef730006e9af9cf730006e9afdcf730006e9af06f730006e9afdef730006e9af
noncomputable def c371trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9cf7b00e349af0037b00e349af04f7b00e349af9ee7b00e349af9ce7b00e349afdce7b00e349af06e7b00e349afdee7b00e349af
noncomputable def c371trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86290202839471) c371trlrl c371trlrr
noncomputable def c371trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 87355340286383) c371trll c371trlr
noncomputable def c371trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4e731c736dcf000001c736dcf000131c736dcf002731c736dcf000000000e9b706f7b00e349af9ef7b00e349afdef7b00e349af000001c72e9b7
noncomputable def c371trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdcf731c736dcf04f731c736dcf9cf731c736dcfdee731c736dcfdce731c736dcf06e731c736dcf9ee731c736dcf003731c736dcf
noncomputable def c371trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760268584283599) c371trrll c371trrlr
noncomputable def c371trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6e7b1c736dcf9ce7b1c736dcfdce7b1c736dcf0027b1c736dcf9ef731c736dcfdef731c736dcf0001b1c736dcf04e7b1c736dcf
noncomputable def c371trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef7b1c736dcf06f7b1c736dcf9ef7b1c736dcf9cf7b1c736dcfdee7b1c736dcf0037b1c736dcf04f7b1c736dcfdcf7b1c736dcf
noncomputable def c371trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2795487316110799) c371trrrl c371trrrr
noncomputable def c371trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 122540189248975) c371trrl c371trrr
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3887301900061103) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3886202388452826) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe39000710000300000), (unpackWindows 31 4 5 0xdef7b9ef7b06f7bdcf7b9cf7b04f7b0037bdee7b9ee7b06e7bdce7b9ce7b04e7b0027b0001bdef739ef7306f73dcf739cf7304f7300373dee739ee7306e73dce739ce7304e73002730001300000), c371t⟩
theorem c371tllll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllll.values = true := by
  decide +kernel
theorem c371tlllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlllr.values = true := by
  decide +kernel
theorem c371tlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 121405840570180) c371tllll c371tlllr (by decide +kernel) c371tllll_closed c371tlllr_closed
theorem c371tllrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllrl.values = true := by
  decide +kernel
theorem c371tllrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllrr.values = true := by
  decide +kernel
theorem c371tllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2658585221732) c371tllrl c371tllrr (by decide +kernel) c371tllrl_closed c371tllrr_closed
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2795452493962060) c371tlll c371tllr (by decide +kernel) c371tlll_closed c371tllr_closed
theorem c371tlrll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrll.values = true := by
  decide +kernel
theorem c371tlrlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrlr.values = true := by
  decide +kernel
theorem c371tlrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3886168013800858) c371tlrll c371tlrlr (by decide +kernel) c371tlrll_closed c371tlrlr_closed
theorem c371tlrrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrrl.values = true := by
  decide +kernel
theorem c371tlrrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrrr.values = true := by
  decide +kernel
theorem c371tlrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2761367619048914) c371tlrrl c371tlrrr (by decide +kernel) c371tlrrl_closed c371tlrrr_closed
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86255828671694) c371tlrl c371tlrr (by decide +kernel) c371tlrl_closed c371tlrr_closed
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 477245953) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlll.values = true := by
  decide +kernel
theorem c371trllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trllr.values = true := by
  decide +kernel
theorem c371trll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3922486272169434) c371trlll c371trllr (by decide +kernel) c371trlll_closed c371trllr_closed
theorem c371trlrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlrl.values = true := by
  decide +kernel
theorem c371trlrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlrr.values = true := by
  decide +kernel
theorem c371trlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86290202839471) c371trlrl c371trlrr (by decide +kernel) c371trlrl_closed c371trlrr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 87355340286383) c371trll c371trlr (by decide +kernel) c371trll_closed c371trlr_closed
theorem c371trrll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrll.values = true := by
  decide +kernel
theorem c371trrlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrlr.values = true := by
  decide +kernel
theorem c371trrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760268584283599) c371trrll c371trrlr (by decide +kernel) c371trrll_closed c371trrlr_closed
theorem c371trrrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrrl.values = true := by
  decide +kernel
theorem c371trrrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrrr.values = true := by
  decide +kernel
theorem c371trrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2795487316110799) c371trrrl c371trrrr (by decide +kernel) c371trrrl_closed c371trrrr_closed
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 122540189248975) c371trrl c371trrr (by decide +kernel) c371trrl_closed c371trrr_closed
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3887301900061103) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 3) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3886202388452826) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 414705037
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 606705037
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c3ce000cffd0cf4cfd03c80c130f0f3cf3c0030f0c3f30ffc003d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1118705037
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1182705037
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1246705037
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c3cf3cf000c3c30fcc3ff0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc0f20cf4cfd3ff43ce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 254705037
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203f83fe030403d00c3c3030f0cfd
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 446705037
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0f20ff8cfd00f433d3ff4f3cffc0c3cfcc0030f0c0330f3c00c1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 638705037
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c3cf3cf000c3c30fcc3ff0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c0f20cf4cfd3ff43fe
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 830705037
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffd03c83fe030403d00c3c3030f0cfd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1278705037
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f20ff80c100c3c3030f003d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1294705077
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f4c3c00c3c3000f00c1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f3bfce033c3cef0c80f2c3cb3ce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 2574705077
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40c100c3c3030f30c1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce03cb0f20f38fce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 8974705077
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f0103070c10c0730100c3c3030f0f01
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfceff380cfc3c83cef3f7c3203cb3ce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 10254705077
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0f3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c80ffd0fff4fffd3c3f433fd0fff000c1000f4f3fd
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f38f0ce0cf38f3ce3fcc800f23ccc80f320fcc80ff2
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc3cf03f3ccfcff033c03cf3ff3bc00f3033cc3cf
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 14094705077
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40c100c3c3030f30c1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce03cb0f20f38fce
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 15374705077
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f70013004c3c00c3c3000040c1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3803fc3383ce03cb0f2033b3ce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 20494705077
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff4f0fd00ff40fc10fff000c1000f4303c03fc0fff00cfc00030fc0c0f0f03cfc033fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff03fffc0fff00fcc0ff00ffc0fce0cf38f3ce03fc83ffd3c0c800f23c338ffce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1310705077
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3fc0cff0f3fc3c3f0303cfc0f3f0fc30fc3c0f000fc3f030000c3c030303c3c3f0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f4f0fdf00f7ffc1000f4c0fd0ff07f3c103f0433c13c307f0c13cf04ffc1
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff20ffc8fff2fcfc833f23cfc80ff23c3cbf032003cbc3fd00ff4c3fd3c0cbf0f2
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f03c3cf30ffcc3c3f0ffc03ff3ce3c03c33ce3c33bf0ce3cf38330f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2590705077
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c1000f4c0010030700c10c3f00001000c3f0300c0f30001
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fc3c3cf00e0cf38300fc03c803f23c3f4f032003cb03f2
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0ccc00), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3870705077
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c1000f4f0fcfc3f000c10c0f030fc000c33030fc0c330fc
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc800f2c03c803f2300cbc032f03f4f0fdfc3f4f032
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce0c03c33ceccf38f3cefcfc8f00e0cfcb33f23cfcbf00e
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f3c03ff00f03c3fcf0f
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 7710705077
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1000f7fff00c0f03c3cff0c3ff30000c3f030030c3f3f0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c00f20cf383fce3c0c8fc323c3f4fcfd3fff4ff32
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8990705077
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d03c0400c100f0430fc000c3f0300c0f00c01
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce0c03c03f23c3f4f032003c8f00e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15390705077
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f001000070001f0004f0fc000c3f0300c0f3f0fc
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4c0fdf03f7f3c1c030433c13cf04003d
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3bf3f2fc03833f23c0c800f2c03c8f3f2
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfc0f3ffcf38f03ffc0ff0f3f
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 16670705077
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c800f23c3f7f0fd3c0cbf0fc00304303c000c3f0303c3f0003d
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffc0fc0f3f0fcfcf3cefcf3bf00e3cfcbf3f20cf38f03f
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 20510705077
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c033c3f3f0fffc3ff30000c3f030ff0c000f0
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd000f40c3d003f400c1003f030fc0f3f003c1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e003c803f20c038fc323f3f4fffd3c0c8ff32
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc303f0f0fc3fce3f038ff0e0cf38003f
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21790705077
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8beac9ec8cf2ae3e75233cf38f9d400223ab27b233c80039d40000000060233380001800022000269233c814f9d4
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11980003820466053eb94119ab8fae50467ce3eb940020eacddd0001565c804002000048d0466000ea740023eacddd
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2799f39ce3e9e66002b8fa799815ce3e9e66ae738f8119a9f5cb200000026248000559b892046601d72c8119f1f5cb2
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8cf3ce71f3e33c815c7cf8cf2ae71f3c0003eacbc70022a7d5938008f1f564e00003ab2f1e33c800a7cf
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282182222) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721264436494) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x39ce2b9c02b9c7d54fa8075e71eae3c0a7beac1d5800280018000), (unpackWindows 4 3 5 0x8cf208cc0088000), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282182222) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721264436494) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1326705077
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f4c3c00c3c30c0f00c1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333c3fef0c80f2c3cb3fe
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2606705077
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f703d33f7c3c00c3c3030f00c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fe03c8cf2f3c8ffe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 7726705077
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7f3c030403df0f033c00c3c3030f0f3c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333fcf2f0c80f233c83fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 9006705077
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4333d0fcf4003d0c0f03c3c003040c3d
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c401tll c401tlr
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0fff8330f3c33c0cfe3fcc800f23f0c8f3fd3fff4f0323ccc833fe
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14126705077
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3203c8ffe33f40c100f4c3c00c3c30f0f3cfd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c403M : Machine 4 := unpackMachine4 15406705077
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403df0f7001f004c3c00c3c3000040c1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc3ff3f83fe03cb0f233fb3fe
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 21806705077
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23fff4f03203ff433fd3cff43ffd000f43ffc00304303c000c3f0300cff0f0fd
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3fffc0fc3ffe3fff8f3fe3c3f833fe03ff8f0ff
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23086705077
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff80f20ffbffef3f403d33f4c3c00c3c300307c32
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 2622705077
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1000f433fc3cff3f3fcfc0f0f0fc000c3f0300c0f3f0fc
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf23c3cbc3fd3c0cbf032fc3f403fd303f7c0fd3c3f4c3fd
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cffbfff2fc0f8f0fe03fc83ff20cfc8f3f2fcfc8fff2
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffcff8f0cffc33ff3cf
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 7742705077
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf3ff3cfccf00f3c0fcf3f03c0ccf00f30000c3f0300c0f0f33c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f4f032000f40f3d3c3f7fffc00307f3fcfc3f0f3fc3fff00cc1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fbf0fe0ffc8fff2fffc833f23cfcbf0f2003c8f0f2033cbf3f2
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcf3c33ff0cf3cffbf3feffff8f3cf
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 9022705077
noncomputable def c408tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x48e2de2b52d40ec5bbb5ce6bad00048e0018f52d40ec5ba35ce6bad27a5b20018f9a8c0e6dba35ce6bad039b6eed739aeb400003b95b018971bc39e000002a2c00003b95b00d8f27950e0000006000000000000018006930e0000006000000680000098906b16e000038674
noncomputable def c408tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0xd26000031e1d000002b7e6020040000800000120d000002b7e4020046b16eba5c487540000000000c2004000003d098080100006c4ab418d300001a0ced0634c00006bcab418d31bc39e3d1ae4b2c9e96c9d4d266bb27a5b3553499aec6f0e7c976b92cb06b16e005bc8754
noncomputable def c408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 80208013775572) c408tlll c408tllr
noncomputable def c408tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x4642de2b6afd00358ae97115b740043c2de2b6afd001cdae97115b7400762005bc56dd003588016f15b7400762ba5c456dd000024456fd9184000080c7a16461000023c56fd918400008f15bf3c4100000395b00787400000e56c02e35000024456fcf104004640018f6a85
noncomputable def c408tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x18b78600000160e000002d803c380800000b60170e0200349800000380a1cf4a0cea69365873d2a6aa9a4d961cf2a000000e02000023cab429c746b16f25dae730d00002033b429c746b16e3d1ae730d001194b88adabf43b16e3d1ae730d0ec5bc976b9cc340000912ad0a71d
noncomputable def c408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 74573016689405) c408tlrl c408tlrr
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 152263256432647709) c408tll c408tlr
noncomputable def c408trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x21cf4a9a4bbb2ba091d4ae9712aaba1cf4a0c7a3b2ba6f0e7d54d25da5800009115b58e7a6f0e79d4d25da5824752005bcaaae00003cb88adf9b80001a0018f424e6f0e780063d195824752000033a3e000001da14c684800001568531a124b66680000ce8f800008f15b58e7a
noncomputable def c408trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x18b7860000b9ef236debc976ba5b998b7af25dae96e636deb8f46ba5b9800762ed7395ade00358bb5ce56b798b7ae3d1ae96e6001d8a35ce56b7800008f15b58eca000024456d63b280001b2e22b7ec6000068b78adfb180000f2e22b7ec600002031ed63b2800d628d7395ade
noncomputable def c408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 974390001350) c408trll c408trlr
noncomputable def c408trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x48e2de55a0a7000004456fcc0dc0048e0019da0a700000031e84c0dc00000f15bf201f000004456fc807c00000f15bf3037003588b7955bd092d99a9aaa6ab2600358800675bd098b786ed74b9f12001d8ae72b5bc098b7868d74b9f124b666833a9aac9800d632e2556f42
noncomputable def c408trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x6b16eed74b895f0e6dbbb5d2e257c3b16eed74b895f0ec5ba35d2e257d8b7869a4bb5d3f0e6dba35d2e257c6b16e8d74b895f9e96cd54d5534de7a5b20019d4d379e96c9d4d5534dc3b16e0000b790f00003ae72b6031c0001ab9cad80c71ac5b80002de43d8b7860c7a35d3f
noncomputable def c408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 80208016548007) c408trrl c408trrr
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 126906027306754) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 596498) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 3 7 0x12e25516f2ad54d54ea6ab12ad079568033b41dae968d74baa9a49d4d2574b88e56c088adfbc56fc00b789a4bb76b9ca35ce64bb5c3d1ae5ce56cb88ac5bc569aaa606753031e8c18f420019d000c780002c0000600000), (unpackWindows 17 3 7 0x13d2d96f0e780091d8b786358b70ec5b8736dc00d62003b1873d2800e6e1cf2a006930000680001c0000800000), c408t⟩
theorem c408tlll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlll.values = true := by
  decide +kernel
theorem c408tllr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tllr.values = true := by
  decide +kernel
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 80208013775572) c408tlll c408tllr (by decide +kernel) c408tlll_closed c408tllr_closed
theorem c408tlrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrl.values = true := by
  decide +kernel
theorem c408tlrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrr.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 74573016689405) c408tlrl c408tlrr (by decide +kernel) c408tlrl_closed c408tlrr_closed
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 152263256432647709) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trll.values = true := by
  decide +kernel
theorem c408trlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trlr.values = true := by
  decide +kernel
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 974390001350) c408trll c408trlr (by decide +kernel) c408trll_closed c408trlr_closed
theorem c408trrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrl.values = true := by
  decide +kernel
theorem c408trrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrr.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 80208016548007) c408trrl c408trrr (by decide +kernel) c408trrl_closed c408trrr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 126906027306754) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 596498) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14142705077
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032fc3f4f032000f7f3fc00304f0fd0cff0f0fcfc3f0303c000c3f030fc0f0f3fc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fcf3fefcffbf0fefc0f8f0fe0cffbf0ff
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 16702705077
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf032003c833fe00304003d000c3f0300c0f0f0fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 20542705077
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd003040fc1000f433fc03ff00ff0000c3f0300c0f03ffc
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3ffe3fff833ff3c3f833fe3c0c800f203fc8f3fe
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 21822705077
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40fc1000f4f0fd0cff03ffc000c3f0300c0f000c1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffe0cffc0fff3c3f833fe3c0c800f203fc8f3fe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1473905097
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c3c33f0c3000c303030f3cfc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0fcfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 2753905097
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c133f3cfc00c0c3030f0001
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c3c83f2c3f703203cb3f2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4033905097
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5313905097
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd33f3cfc00c0c3030f00c1
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2c00fc030fcb3f2c0c80f2c3c8ff2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 7873905097
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df0f0cfc00c0c3030f3cfc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 11713905097
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cb0fd00f40fd00cbcfc0304c3c00c0c3033f30c1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03c003c00cff20fcb3f2ffc8c03
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 15553905097
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c133f3cfc00c0c3030f0001
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcff2ffcbc03c3c83f2c3f703203cb3f2
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 18113905097
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 20673905097
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 469105097
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc30338f3d03cbc0330f40c100f4c3c00c03303cf033d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 472305097
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f203380c100c0c3c0c0403d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 478705097
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce3cf40f2f00cc3d030403d000403030f0f3c0c0433d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 491505097
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd030403d00c3c3030f0c3d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 533105097
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e3038c03030403d00c003c30f00f2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 536305097
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e030403030f003d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 555505097
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40c100c3c3030f003d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbcfe30fbc3e33f83fe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 4417905097
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd33f3cfc00c0c3030f00c1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcbc03303f3f203cb0f20fc8ff2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 8257905097
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f030403d00c003c30f00f2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9537905097
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc03030403030f003d
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 21057905097
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0c100c0c3c03f003d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 744305097
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3303c83fe3ff803d33f4c3c00c3c300307cfd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 747505097
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 853105097
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd00304003d3fcf00f3c0fcf3ff3c3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f33c3ccf033fc0cff0f33cf3bf0ce0cf3bf00efc0c800f23c33bf3ce
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 856305097
noncomputable def c436tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3100400076233956c0004d88ce55b001130db9155c0000000000c015247000003000004c000054b004130db9155c
noncomputable def c436tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x188ce6d34041e0db9173500002435c4104000062339b1d0001000002c34000090d710114d52400036c74011e0db91735
noncomputable def c436tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2430010369) c436tlll c436tllr
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1135586188e1401d5618623850135586188e1444d50d8623850075436188e1404d50d8623854135436188e1444d50036238500041b90d79c404d5003623850104c36e43554001062339b4d0004c36e4355401130db90d5500011b90d79c504d500362385
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18827418445) c436tll c436tlr
noncomputable def c436trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2339b4d0844d50036e4264135400db909800008ce6d3124d52400001c0800008ce6c70200000000b4c4804d50036e426
noncomputable def c436trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x44d8623395800076188ce560004d8623395801130d88ce5600011b90d713800106e435c4e0004c3623395804130d88ce56
noncomputable def c436trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1849908302) c436trll c436trlr
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4135400db864c04d56188e13b1135400db864c04d50d88e13b013540000240c01d50d88e13b00755862384ec75616186188e1d5843618623935610d86188e1d58400d8623935610000d86e00011b9174de800106e45d37a4d58400d8623935616186188e
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4481287245398) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 286789487436677) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x36e46188c36230036d86180d86000d862339b90d0000c0000), (unpackWindows 12 3 6 0x4135444d50135401d50104c01130004c00104d5240007000100000), c436t⟩
theorem c436tlll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlll.values = true := by
  decide +kernel
theorem c436tllr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tllr.values = true := by
  decide +kernel
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2430010369) c436tlll c436tllr (by decide +kernel) c436tlll_closed c436tllr_closed
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18827418445) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trll.values = true := by
  decide +kernel
theorem c436trlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trlr.values = true := by
  decide +kernel
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1849908302) c436trll c436trlr (by decide +kernel) c436trll_closed c436trlr_closed
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4481287245398) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 286789487436677) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 872305097
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fef0c80f23ff803d33f4c3c00c3c300307cfd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 875505097
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4865905097
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f2c0c80f2c3cb3f2
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 12545905097
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc0f20fcbc3300f40c10f04c3c00c00f033f00fd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 25345905097
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd33f0ffc00c03f030f00c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1109105097
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30f38ffd03cbc330cf40c100f4c3c00c03303cf0cfd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1118705097
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cc0f20f3833333f403d0cf4f3c00c0c3c0304ffd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1128305097
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f20ff803d00c0c3c0304cfd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1131505097
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1173105097
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2030403d0cf433c00c033030f0f3c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330f38fcef0cccf3
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1176305097
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333338fcefccc03d0cf4f3c00c0c3c03040f2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1195505097
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 8897905097
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2030403d0cf433c00c033030f0f3c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10177905097
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc03d0cf4f3c00c0c3c03040f2
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21697905097
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f2f0cc0c100c0c3c0ff003d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 5313905197
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0f20fc800f03f40c100f4c3c00c0c3033f0032
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 18113905197
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2c0c80fdc3f40f2c307cfc0304c3c00c0c3033f003d
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffc033fcbff230ff0ff
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 18305905197
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c3c03040f2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 18945905197
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3300f40f2f3f003030f0cfc0304c3f
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 5838864817
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0f383f2033803333f4c3d03f40c100c0c3000f40f2
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14094864877
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f403d30f70fd03070013004c0c00c0c3000070c1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfce0f3b3ce00fcff203383f203cb0f2cfcb0ce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14094865077
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3233f7cfd03f403d30f70fd0307001f004c3c00c0c3000070c1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffff3b3ce3f3803fc33bff2033b3f2c3c83f23fc83ce
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18638864817
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20338cfdf3f40f2c30403d00c3c300304c3d
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffff38c330f3b3ce3f3bc33
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 222864817
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c80ce00f40300304c3d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1566864817
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d00c00c100f40f2
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 542864817
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2966c9d2b39001a00022b4f66c9d2b396d9b274ace4003c9d2b21000000006000000003201000800016340038232b21
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5a808cace4f6a0232b396da808cace5b668232b396da9274ace696a49d2b393d9a08cace69668232b39
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059323718457) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb52ce93a92407b3a4ea49b36ce93a925b6a00008c56d9a000231696680008c53da8000231696a00008c5
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2da480003a4838200011920e0acdb0011a49b36d193a926d4b464ea4901ec0046926d4b0011a49
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33091283529) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1058306787525) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b0011936b36d193a4dad4b464e936000000464dad4b3a4e9360001193a47807b3a4e936b36ce93a4d807b464e936
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ec0045b4acdb464e6d2b52d1939b4ad4b3a4e6d2b52c00464d807b3a4e6d2b36ce939b4807b464e6d2
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082444413238) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3da92749d6db66c9d275ba59b2749d6c003c9d275bb52c0045b4800049d2403000008c900cf66c9d275b
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5a808c9d6cf6a023275b6da808c9d6db66823275ba5a92749d6c003823275b3d9a08c9d6e966823275b
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1883957438299) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082444412626) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61139230) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11949d200231939d270000), (unpackWindows 11 3 5 0x16a5acdb00f6a5a8db50f6a52cd6d9a7b340038000), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059323718457) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33091283529) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1058306787525) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082444413238) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1883957438299) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082444412626) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61139230) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 8478864817
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f403d00c00c1330703d
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce0ccccf23cf7f3d03c80ce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 21278864817
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7f3d03f733df0f433d3cf703d3f0403d330403003c00c10f04c3d
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338ff203383ce33cbffd03cb3fdf3f43fd3ff43f2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 8542864817
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f03380f233c8cce3cf7c3d0cf403d00c00c130f7f3d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 21342864817
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7f3d0cf4f3d03f403d30f40c100c00f00f07c3d
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33383ce3f383f23fc80f23ff7ffd33c80ce
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 5870864817
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c8cfdf3f70f203f403d30f40c100c0c30c3070fd
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f00cf033303f3fe3ffb0feffc80fe0ffbffe
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 14126864877
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f70013007c0c00c3c3000040c1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3fc3f83fe03cb0f203fb3fe
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 14126865077
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f7001f007c3c00c3c3000040c1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3fc3f83fe03cb0f203fb3fe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 18670864817
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfdf3f403d00c3c300304c3d
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 126864877
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1c33000100c000c0333001
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c303fb0fe03cb0f200f80c3
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 126865057
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d00c00fc0304c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 8254864817
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d30f7c3dccf4fc100f40c100c0330330703d
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf03f8cfe3ff80f233cbffdf3f73fd0cc8ff2
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 21054864817
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd00f43c13f040c100c03f0330703d
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff0ff80fe33f8ffe0fc80f233cbffdcff4ffd0cc8ff2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 766864837
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0fec3c80fe0fccc3dc30403df330030c030ccc03040f2
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 766864877
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1f33000100c3c0c3333001
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe03cb0f2c0f8cf3
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1679024817
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2303f7003d003f7c0fdf030400c1303043030000c30030cc0c0003d
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0ce0c338f0ce3000ff3f20c03b33f200fc833f23cfcb300e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 14479024817
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c0fdf03f400f200304003d000c03030cc0c000fd
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc338c003300fc30ce3cfcbf3f20c038f0ce
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 8271024817
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0f200c00c100f4c0e
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 14671024817
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc8c0fdf03f400f200304003d000c03030cc0c000fd
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc3003000fcc03f3c33bf0cefcfc8300e0c338c003
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 21071024817
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d03f43fd3fc00c100c00f033c03c1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1999024817
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 3279024817
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200f40fdc3f40c100c0c3000070c1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 4559024817
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0fd00c8c32c30403d00c0c3003040fd
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 5839024817
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338033c0ccc0ecfc8ff2ffc8cce
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 9679024817
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403dc004c0100c0c300007c01
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 10959024817
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0fd30cbc32c30403d00c0c3003040fd
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 12239024817
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd03cb0f20ff73fdc3f4cfdf3f4ffd
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfce333bcce3fcbff230383ce
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ccff33f0cc333cccf00f
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 14799024817
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ecfc8ff2ffc8cce
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 16079024817
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fdc004c0100c0c3000040c1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 17359024817
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0fd30cbc32c30403d00c0c3003040fd
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 18639024817
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203c8cfdf3f70f203f70c100f7c3000c0c3003070fd
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fcc33f0ccc3fff3b3ce3f3bcce3038cce0f3b033
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 21199024817
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304ff0ffc00c1f3c03f000c0c3033c33f0
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff403dcf04fc1ff040fd
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cceffc8c0e333b3f203cb0f20fc8ff2
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 22479024817
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f40fdc3f4cc1f3040c100c0c30c30403d
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce3fcbff2f3c83f2cfc8c0e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c495M : Machine 4 := unpackMachine4 23759024817
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0fd03cb0f2c30403d00c0c3003040fd
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033ffc8c0e0fcb3f23fcbc0e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 8911024817
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf3303833d03c80c100c033000f4f0e
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 21711024817
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d03f43fd3fc00c100c0cf00fc03c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 725424897
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f338033c0ccff230383f203cb0f2cfc8cce
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 725425097
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dffc003c0307f3000c3c300cc3cf0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3ce30ccc0e33f4ffd03c8f0e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1317424897
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec03cc3e03cb0f20ffb0c100f4ccc00c3c300304cfd
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2597424897
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffb00f30f80f2c3c83fe00f40c1c304ccc00c3c300004cfd
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3877424897
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d33f7cfdf3300c100c3c3033330c1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 8997424897
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3fecffb0f233f40f230fb0c130040c10004030f0c0cccc00403d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 10277424897
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefff8c3ef0c80f20ffbcfd00f4cfdf330030f0c0ccc0304c32
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15397424897
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc3fecffb0f233f40f230fb0c130040c10004030f0c0cccc00403d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 16677424897
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7ccc00c3c3033300c1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 20517424897
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3cfc03ff03ffc0f0f0000c0f0300c3c033f0
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4003d0c3f4ffcc0cf30f3cc0ff3000c1
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe0cff80ff203ff43ffd003c8303e
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 21797424897
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cc100f703df3300c100c3c303330cc1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff8ffefff8c3e03c8cf2f3cbc3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23077424897
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f7ccc00c3c3033300c1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbc3e33cbcf230f83fe
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 7717424997
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f33cf000c3c30fcc3ff0
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e0ff80f20cf4cfd3ff4c3e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1317425097
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d33f3cfc00c3030f0c00c1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3fe3ffbffef3c8c3ef3f40f233cbc3e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 2597425097
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c307cfc00c3c3033f0001
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefff8c3ef3f40f2c3c83fe
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 3877425097
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d33f7cfdf3f00c100c3c3033f30c1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 10277425097
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f230f83fe030403d00c3c3033f0cfd
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14117425097
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff80f230f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 15397425097
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7c0103070c1f3f000100c3c3033f3001
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fcff8ffefff8c3ef3f40f2c3c83fe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 16677425097
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe30fbc3203c83fe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 20517425097
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f230f83fe030403d00c3c3033f0cfd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21797425097
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f230f83fe030403d00c3c3033f0cfd
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 7717425197
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0cfc3ff3f3000c3c300cc3cf0
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0ff80f20cf4cfd3ff4c3e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 431024937
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f80c100c000c303003d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 431024957
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e0304030303003d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 3311024817
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd03c803d00c3c30030703d
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4591024817
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f233f7cfd03cb0c100c3c30030403d
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333cffe30f83fecffbffe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 5871024817
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203c8cfdf3f70f203f70c100f7c3000c0c3003070fd
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03f033f0cfc0ffffb3fe3ffbcfe30f8cfe0ff8033
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 9711024817
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd3f3f4333d00304003d030f43f3d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c526tll c526tlr
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f3fccc330f3c33cfc330fff8f033033f800f20c0f83c3e0cff8f333
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 12271024817
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f0fffc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0f8fffd003c803f23c3f4fcfd000f40c3d003f4f3fd
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c03cf3333fccc000f000ccf0330f3f833fe0fff8fc33
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3cc3c3f0f0f03cfc0f0cc3cff0f
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 16111024817
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f40f200f7c3d33f7c01030400100c3c30c0070c1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef0cfc3f0ffb3fe30f8cfef3f8ffe
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 17391024817
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ffbc3e0ffbffe03c8cfdf3f40c100c3c3000f4c3e
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 18671024817
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc3303c8cfdf3f40c100c3c3000f4c3e
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 22511024817
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83fd3ff7ffd00f4cfd00c3c300307cfd
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 23791024817
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3303c8cfdf3f40c100c3c3000f4c3e
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1071024937
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330cf40c100f4ccc00c030c3f300f2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1071024957
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc03d0cf4fcc00c0ccc03040f2
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 245424997
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c8c3e0304030033003d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5887024817
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c0fd03c80c100c0c3000f43f2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10687024817
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033cf3ef0f833efcf8cf20cc80f200f40300cc00c10cf4c3e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 11327024817
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc80f20ff433233c803d0cf40c100c03f00f040fd
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cffff80f3333ccfef3f8f3ef0f833efcf8ffe
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 18687024817
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff8f0330c0f833fe3cff8f0fdfc3f400c1000c3f030000f400f2
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffc00ff0c0fff03f3c3fcf3ff
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 4226384897
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f30700c00c303000300c1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000cc03303ccf2c0c80f2c3cbcf2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 4226384957
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f03c803dc0cb0f20307001300700c00c000c00070c1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 4226384997
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03c00f20000c300300304003d000c0000c30030c032
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 4226385157
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cc1f3040c100c003cc0f30c1
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4226385177
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb0c100f703c00c003c03040f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 4226385197
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f2000f4033d300c8c33c00304c03c000c0033000cf00cc1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f3cc30c03f300fcc30c0cc3333cb30030c30c3cc3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 4290384817
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f03dc0cb0c100c00c100f40f2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 4373584817
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c00ecc00c00fd300c800c1000c03030000f400f2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4389584817
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0fdc0c80f2c30403d00c0c3003040fd
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333c03ecfc8ff2ffcb03e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 4405584817
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000f403fd03ff43ff0000c030f00cfc000c1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3cc3fe03fc8c03e303f8cffe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4552784817
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200f40fd33f40c100c3c3000070c1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcf38c33303f00ec3c83f2cfc83ce
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 4555984817
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f3ce30cc0cec3c800e0f3b03233f4032c304030f0c00c100f40f2
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 4559184817
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2c0c8cfdf3f40f203f70c100f7c3000c0c3003070fd
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc33303f0cfff3b3ce3f3b00effc800e0f38033
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 4565584817
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e999bd03e00000e08000519999d00080001634000319999d7c0e000ee94003de8ccc0001e3bd3300003b18ccc0000000006020748000180000f46333000000003201
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf466613c003de9984f7c0e000120c007800082f000ec66613c078518c66601e17a319980f80077a1e00014ccce08000000b79201e0c6319980780ef4666
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53687170) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4cd199633201dc77a5e8ca318c6300018000), (unpackWindows 5 3 5 0x1f0001ef81c0038000), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53687170) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4568784817
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fd0f040c1c3073c1cc04c010c0400100c3c30c004f01
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3cecf38c0fc0383f2cfc80f20ff7032c3cb0ce
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 4575184817
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1c30403df3c0ff000c3c3033c3ff0
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f20fcb3f2fff70320ff73fd3ff40f2
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccc33f0cc333cf38fcec03b0ce0f3bfce
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0ffcccc0f0c3ff0f
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4584784817
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3fe03cb0f2cff803d33f40c100c3c30c307032
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4587984817
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcfdc0cbc32c30403d00c3c300304cfd
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fffe30cfc330ffb3fef0f8cfef3f8ffe
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4591184817
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf30ccc0f0ffb0f2c0fb3fec0c803d33f40c100c3c30c3040f2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4597584817
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc03ff0cffc333f0000c0f0300cfc0f3f0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd03ff4cffd0fff730fd03f04003d0c3f403fd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fef03f803fe30ffb3ff2003c80ff20ffc8c0fe
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3c300f33ffbcffecc0cc33cf
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 4600784817
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc100c3c300307cc1
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbff2c0fb0fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4603984817
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c80f2c3cbcf2f3f403d33f40c100c3c30c307032
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccffffb3fe3ffb0feffcb03e0ff8c33
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4866384957
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03c803dc0cb0f203073013c070cc00c00cc0c070c1
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 4933584817
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3f703203c803d00c00c1c3040fd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c33
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 4949584817
noncomputable def c564tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33003cc0fc300ccc333303c0c03c30000c03030cc0c33c30
noncomputable def c564tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4033d03cf400fd03304003dcfcc0ff30003040c3d
noncomputable def c564tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c564tlll c564tllr
noncomputable def c564tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8cffd300c8cc320f3f73cfdcc3f40cfd333f4c3fd
noncomputable def c564tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc833f2ccfc8cff2333c803f2003c8c0f2033c8c3f2
noncomputable def c564tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c564tlrl c564tlrr
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c564tll c564tlr
noncomputable def c564trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0338cf0ef3c38c0cef3038c30e3003bc00e3303bc30e
noncomputable def c564trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf3033cf0cf3333f0f38cfcef333803ce30f3bcfce
noncomputable def c564trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c564trll c564trlr
noncomputable def c564trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3c0f0cc3f330f0c03f300fcf3cf33f3cffcc3c0f
noncomputable def c564trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3f33cf3cf3f3fcf0f33f3ccf0c33f30cf3c33cfccf
noncomputable def c564trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c564trrl c564trrr
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c564t⟩
theorem c564tlll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlll.values = true := by
  decide +kernel
theorem c564tllr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tllr.values = true := by
  decide +kernel
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c564tlll c564tllr (by decide +kernel) c564tlll_closed c564tllr_closed
theorem c564tlrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrl.values = true := by
  decide +kernel
theorem c564tlrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrr.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c564tlrl c564tlrr (by decide +kernel) c564tlrl_closed c564tlrr_closed
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trll.values = true := by
  decide +kernel
theorem c564trlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trlr.values = true := by
  decide +kernel
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c564trll c564trlr (by decide +kernel) c564trll_closed c564trlr_closed
theorem c564trrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrl.values = true := by
  decide +kernel
theorem c564trrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrr.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c564trrl c564trrr (by decide +kernel) c564trrl_closed c564trrr_closed
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 4965584817
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203f70fdc0cb0c100c0c30030403d
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb03e
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4981584817
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd300c803fd000f4c0fd0cff43ff00030433f0000c0f0f003fc00fc1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcfcc0cc300f3c33cc3fe03ffbc03e0cfc80ff2303f8cffe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 5013584817
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd00304003d030f43330000c030300f0c03f30
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303803f230038cf32300c8cc3230cc800f2
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0ccc3ce33c38c0ce33338cfce
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 5045584817
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c300f0cf3ccffe303f8c3fecc0cc00f203ff4c0320030400300cfc03ff0000f40ff2
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 5077584817
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f30403dc0f70c100c30300304cc1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033c00ec3c8cf2f3c8c33
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 5093584817
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcb0fdc0c80f2c30403d00c0c3003040fd
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0f8c333fcbff200f8c0f
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 5109584817
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320cff40ffd303f40fc1000f403fd003040ff00ffc0f0f0000c0c0f00cfc033c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf3033f30330c03cf0cf03ff8c0fe30ffb003e0cfc80ff2f00f8cffe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 5525584817
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043f303fcc000c13c0c00f30000c0c0300c0c0cf30
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd003f430fd033f40f3d0f304003d300f4cf3d
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c3c000cc003f000c03f20c3c80cf20f3c803ce
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0fc3cff0f0c33cf00ff0f0cc00f0c03ccf0f
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 5535184817
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1330c03c303f0c0f030000c0c0300c0c00c30
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c830fd003c8cc3d000f4c03d030f400fd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033300fcc0303c0fc00300f3b00033000f0c03
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c3c0f3f03cf00ff3c0cc00f0c03ccc0f
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 5557584817
noncomputable def c574tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19680018db067e1b9d76c21f86e75db001e000636c19686e75db0000000006000006e7518001e1b9d76c21686e75db0
noncomputable def c574tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21f7ee75dc0659fb9d7702167ee75dc067dfb9d7700007ee75dc067e000636c21f80018db0001e0023700077ee75dc0
noncomputable def c574tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295660121520) c574tllll c574tlllr
noncomputable def c574tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11b9bd00013a8c804002000058d0009b9d56361f78018dc0659e00637021678018dc067de00637000000003201
noncomputable def c574tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cf831b9bd000e0c6e6f60cb031b9bd7c2c0c6e6f60cfcebb9bd000f3aee6f60cb4ebb9bd7c2d3aee6f5f0fcebb9bd
noncomputable def c574tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82557373) c574tllrl c574tllrr
noncomputable def c574tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078138816) c574tlll c574tllr
noncomputable def c574tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cf831be41000e0c6f9060cb031be417c2c0c6f9060cfcebbe41000f3aef9060cb4ebbe417c2d3aef905f0fcebbe41
noncomputable def c574tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19fe00185ed01f800617b596e00185ed85b800617b59fe6e755ed01f9b9d57b596e6e755ed85b9b9d57b61fe6e755ed
noncomputable def c574tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134467788353) c574tlrll c574tlrlr
noncomputable def c574tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f065773fda00018dcea78f065773fdab4195dcff680004eab79200008dcce0800057733820000002de480005773a9e
noncomputable def c574tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be18dcff6bf066373fda03e18dcff68f066373fda3be15dcff6acf85773fdafbe15dcff6ad066373fda
noncomputable def c574tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66663694298) c574tlrrl c574tlrrr
noncomputable def c574tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2335925437933) c574tlrl c574tlrr
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134467787197) c574tll c574tlr
noncomputable def c574trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0b030b7f27c3f3aadfc8003830b7f2832c0c2dfc9f0b4eab7f2fbe18dcff68003ceab7f2832d3aadfca0cfceab7f2
noncomputable def c574trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf066373afe3be15dcebfacf85773afefbe15dcebfbf065773afe7c3e0c2dfc8f065773afeb4195dcebf80f85773afe
noncomputable def c574trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254726805490) c574trlll c574trllr
noncomputable def c574trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ee7582f03e0000100cf060000c23001e00020becf86373afefc198dcebf80f86373afe3be18dcebfbef86373afe
noncomputable def c574trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21f7801882f659e00620be167801882f67de00620be1f7ee7582f659fb9d60be167ee7582f67dfb9d60bc077801882f
noncomputable def c574trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32193861679) c574trlrl c574trlrr
noncomputable def c574trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094091348734) c574trll c574trlr
noncomputable def c574trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0f831b84f832c0c6e13df0b031b84f833e0c6e13e0cfcebb84f000f3aee13e0cb4ebb84f7c2d3aee13df0fcebb84f
noncomputable def c574trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f066373b57fbe15dced5cf066373b57b4198dced5cef85773b57b4195dced5ff065773b5703e15dced5ecf85773b57
noncomputable def c574trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032494463831) c574trrll c574trrlr
noncomputable def c574trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78000866f3be0000318ecf80000c63fbe0000318ed060000c633be18dced5ecf86373b57fbe18dced5ff060000c63
noncomputable def c574trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87e000619be168001866f67e000619be1f86e7566f65a1b9d59be1686e7566f67e1b9d59bd968001866f
noncomputable def c574trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32328078959) c574trrrl c574trrrr
noncomputable def c574trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66676276055) c574trrl c574trrr
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940685391) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3090333253594) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x31b9d76046c00c6e75c6e75dcc0040000), (unpackWindows 24 3 5 0x7c3f067df0b419687e0cfc216832d0fbe167c0ef801f001e10fbd9f7c2cf659e03bc007fe0cb41878300038000), c574t⟩
theorem c574tllll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllll.values = true := by
  decide +kernel
theorem c574tlllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlllr.values = true := by
  decide +kernel
theorem c574tlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295660121520) c574tllll c574tlllr (by decide +kernel) c574tllll_closed c574tlllr_closed
theorem c574tllrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllrl.values = true := by
  decide +kernel
theorem c574tllrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllrr.values = true := by
  decide +kernel
theorem c574tllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82557373) c574tllrl c574tllrr (by decide +kernel) c574tllrl_closed c574tllrr_closed
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078138816) c574tlll c574tllr (by decide +kernel) c574tlll_closed c574tllr_closed
theorem c574tlrll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrll.values = true := by
  decide +kernel
theorem c574tlrlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrlr.values = true := by
  decide +kernel
theorem c574tlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134467788353) c574tlrll c574tlrlr (by decide +kernel) c574tlrll_closed c574tlrlr_closed
theorem c574tlrrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrrl.values = true := by
  decide +kernel
theorem c574tlrrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrrr.values = true := by
  decide +kernel
theorem c574tlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66663694298) c574tlrrl c574tlrrr (by decide +kernel) c574tlrrl_closed c574tlrrr_closed
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2335925437933) c574tlrl c574tlrr (by decide +kernel) c574tlrl_closed c574tlrr_closed
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134467787197) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlll.values = true := by
  decide +kernel
theorem c574trllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trllr.values = true := by
  decide +kernel
theorem c574trll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254726805490) c574trlll c574trllr (by decide +kernel) c574trlll_closed c574trllr_closed
theorem c574trlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlrl.values = true := by
  decide +kernel
theorem c574trlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlrr.values = true := by
  decide +kernel
theorem c574trlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32193861679) c574trlrl c574trlrr (by decide +kernel) c574trlrl_closed c574trlrr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094091348734) c574trll c574trlr (by decide +kernel) c574trll_closed c574trlr_closed
theorem c574trrll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrll.values = true := by
  decide +kernel
theorem c574trrlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrlr.values = true := by
  decide +kernel
theorem c574trrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032494463831) c574trrll c574trrlr (by decide +kernel) c574trrll_closed c574trrlr_closed
theorem c574trrrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrrl.values = true := by
  decide +kernel
theorem c574trrrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrrr.values = true := by
  decide +kernel
theorem c574trrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32328078959) c574trrrl c574trrrr (by decide +kernel) c574trrrl_closed c574trrrr_closed
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66676276055) c574trrl c574trrr (by decide +kernel) c574trrl_closed c574trrr_closed
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940685391) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3090333253594) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 5567184817
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1033043f303fcc000c13c0c00f30000c0c0300c0c0cf30
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c80cfd0f3f400f233cf400fd000f4c03d03cf430fd
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f03c330f0fc3c3c000cc0030f3c803f200ffbc003
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3f0f3fc3c30cf0c03cf00f33f0fcfc33003ccf0f
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200643) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200643) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 5826384817
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 6146384817
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c1f0f0433c1c0f0700c100f04c3c1cc3c3c0f00c3c300f0000c000f0303c000c1
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f2003c8c3fdf0ff700f200ff4c0fdf03f400fdfcf04003dc03f703fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033fffc80033cffcbcff20ffc8fff2c3fcbf3f203fcb33f2f0fc833f23cfc8cff2
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cf0cffc33f33cf0c33cc0cff033fc00fc003cc00f0c03f30cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8386384897
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cf0f3303cff200cc3f203cb0f2cfcb033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8258385077
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d00c003c0304c32
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8898385077
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf3f3c0307c3c00c003c30f033c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fcf2f0c80f233cbc33
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 10955984817
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 10987984817
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3f4c32f0c803d00c3c300304cfd
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fffef0cc3fef0f8cfef3f8ffe
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 14085584877
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200383ce030403d00c3c300330cfd
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 14085585077
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4cfd3307cc100f70fc0307c3000c303003f30c1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff3ce3f3bfcef3c8c0e03cb0f233c83ce
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14085585097
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f40f20f380c100c3c3003f003d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14155984817
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8cfd00f703df3f70c13307c3000c30300307cc1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300f0ce0f3800e33cbcf2033b3ce
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 14219984817
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70c100f700100c3c3000040c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff3ce300c0ce03cb0f200383ce
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 14283984817
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff3ce300c0cec3c800e0f3b03233f4032c304030f0c00c100f40f2
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 14347984817
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfd00cb0c100c3c30030403d
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003300f3ce00380ce0f38003
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 14539984817
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 14603984817
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c592M : Machine 4 := unpackMachine4 14795984817
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 14859984817
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00cb0c100f4cfdc007c0100c3c3000040c1
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcfceff38c33c3383cec3c800e033b3ce
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 14923984817
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcfd00cbc32c30403d00c3c300304cfd
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fffce30cfc330f3b3ce00380cec338fce
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 14987984817
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbcfd00c80f2c30403d00c3c300304cfd
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff38c33f0cf3ce033b0ce0f38fce
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15243984817
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 14101584817
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f38c3f3ff433d33f40f20307cf0ffc033000c3c30fcc003d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 14299984817
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cb30fd300c8003d000c0f0300030430fd
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc80f320fcc8f332fc0c83332ccccbf332
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c598tll c598tlr
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf3c3fcf0ff0c3fc00cf0c30cf0fc3ce00f38c3ce3033bff32003cbc00ef033b3003
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 14555984817
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c100f7cf000c3c30fcc3ff0
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc3ce3ff433203c8cc3
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 14619984817
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c803d0cf4cfdf3c3ff000c3c30fcc00c1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0f38c0303c800e0c38f03
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 14939984817
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ed0e0b37c800060ecdf20000e08000435438200014d50e080078003ecd49d20000e080000003201000000006000f98000180000800016372748000382
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38070d66000ecd5359b37cea9aa5e3e6e003359af9b800cd6601f2066a97b37c819aa5e0000386a8780006a9aa1e000001f68f807cea9aa5e
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46994) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337cd354bea01f2000e1d807cb354beacdf2cd52fa807cd354beabe6f4d5359b37c800cbeabe6ecd53598003d354d663e6f4d5359807c8070bea
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9bea9acd3000e01f734c0038e1acd3000faa6b34cf9bea9acd33e6e000f30cf9b819acd3be4e000120c00780009afbe6e00032cef9b819acd3
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001666905219) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072587689318) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3eea9a1c34066a9aa335400e000300018000), (unpackWindows 11 3 5 0x19be407cdf373e6e003f274a4e9be4e749c0038000), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46994) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001666905219) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072587689318) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 15259984817
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff330fc0f20f38cf300f4cfd00c3c300304332
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 14495184817
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0c0cc3f03c8cfd3ff43ce00f7ff00307f3000c3c30f3c033d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 14623184817
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff403d0cf4cfdf3c3ff000c3c30fcc00c1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cf0330fc00303c800e0f38c03
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 14687184817
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fc3ce3ff40f2000c33d030403df3c0030f0c3f30ffc0cfd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 15199184817
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f03c8cfd3ff43ce00f7ff00307f3000c3c30f3c033d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 15263184817
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f03c8cfd3ff43ce00f7ff00307f3000c3c30f3c033d
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 15327184817
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c100f7cf000c3c30fcc3ff0
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc3333ff40f20f380f3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 14117585077
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8c3f0ff80f2f0f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 14117585097
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3ff80f20ffbffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 14120784817
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20ff803d00c3c300304cfd
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 14187984817
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c803dc0f4cfd0304cc100c3030f0c3cc1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefffbc0333fbcfe33cbcf2f0f83fe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 14251984817
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c803d33f7cfdc0040c100c3c3000070c1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffbc03f3f83fec3cbc3e33fb3fe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 14315984817
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcfdc0cbc32c30403d00c3c300304cfd
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffffe300fc030ffb3fef0f8cfef3f8ffe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 14379984817
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbcfdf0c80f2c30403d00c3c300304cfd
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc003c00fc03cff8ffe33fbcfe0ffbffe
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 14571984817
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfdf3f7c3200f4c3d00c3c300307c3d
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3ffbffef00fcfef0f80fe33f83fe
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 14635984817
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbcfdf0c803d00c3c300304cfd
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffef00c3fef0f8cfef3f8ffe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 14699984817
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbcfdf0c803d00c3c300304cfd
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fcffe33fbcfe0ffbffe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 14827984817
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 14891984817
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cb0c100f4cfdc007c0100c3c3000040c1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffbc33f3f83fec3cbc3e33fb3fe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 14955984817
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 15019984817
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 15211984817
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 15275984817
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 14133584877
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f403fd03f04ffcc00304003d3c3300ff03ffc0f0f0000c0f0303cfc0f3cc
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0ffffcffef0ff80ffe0c0ffc03ef03f800f203ff43ffd03fc803fe
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 14133584997
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f7cccff300c10fc3ff000c3c30f3c3c0c
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f233f43fd3ff43fe
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 14133585077
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd00ff400c103f04003d3c3f0f3fc000c0f03003fc0fffc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffffffe0c0fc33fffc3f803fe003c80ff2fc0fbf3fe
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 14133585197
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfff00c10f07c3c00c3c300fc3cfc
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3f233f43fd03c83fe
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 14136784877
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4f3320100080000e34000000320103633ccdd922d8cf3376400003ccc8062d8800376403623ccdd922d88000180000000006000d880001800362000dd922d88f33764
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b16cf33cc5000801e6b35b168f33cc56c5a000f3140068f33cc5001b3ccf3140d8cf375398b633cdd4e40d88f37539036200254e62d880095398b623cdd4e40068003cc5
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861063019173) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d8cf356aa000001e66da2d88f356aa8b620055aa80d88f356aa03633cd5aa80000f3569200013cd5a49b17000048e6c5401e6b75b156679add0000001da480d880156aa
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b99e635db16e6798d76c5a000235c00680798d76c5a01e635db170079bce6c5d99e6f380d8e6799b68b6201e66d800066799b68b6399e66d8006800089f
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58116774326) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 644324045) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x333c80799e663ccc0018000), (unpackWindows 5 3 5 0x45b10362d8b40068000), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861063019173) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58116774326) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 644324045) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 14136785077
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fd03ff4f0fd000f430fd00ff4fffc00304f0fc000c0f0303cff00fc1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0fffbfffe0c0fc03fe0cffbf03e003c80ff2fc3fbf3fe
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 14136785097
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x362bcadf922fbaf2b7e403623cadf922fb8f2b7e4bbee3cadf900d880037e48bee000df92ef48000180000000006022f4800018003620000602efb80037e4
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20079acd000995e6b340068003cc5001a3caf314006af2bcc500080000e35b178003ca50000000c8040000f332010000bccc805f778003ca5
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228656908260) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22fb80795bebbee01e56f800000799b6000195e66d80d880795be0000001da480000f356927dde3caf375b17af2bcdd7ddebcaf3740002f35692
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x680798d7001b95e635df778079baf6c5f95e6ebdf77e579baf7dde000123c006800089f8bef95e56faefbe5795be6c5e000123db178079baf
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58222679486) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861750013149) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32bc80795e563cac0018000), (unpackWindows 7 3 5 0x177de2fb81b17dded8bc0068000), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228656908260) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58222679486) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861750013149) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 14139984877
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3eda000fbb5bb68003eed000800012376ddd7f5b7c0000000c8040078003ecddb763ed6df36dd800387401f63ed6df36dd8000180000000006000f9800018001f6000e1d007dd7f5b7c
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f6af807d800b6c201f7fafead807df6bfab6db77dafeadb6ddfebfab601f601f6ad800076bfa9e0001fafea79bb8000058e00015fd4e08fb8000058e00000025e4b6dd807dab6
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16470914) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eda3ed7fb8003d7f5fee000e3ed7fb807dd7f96dadb775fe5b68fb68fb5fee01f63ee5b68fbb7ebfcd66eedfaff358fbb76bfcd63eec01f7359bbb007dcd66eeddaff35b6dd8fb96da
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfb6febfde76edbfaff79cfb6f6bfde73eda01f779dbb6807dde76edbdaff79c003807ddd7000fdaff75cfb68000daf6edb5fd7fb800780009a76eda00036bc003febfdd7
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079873855470) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770310244034) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1faffb5f807dafea3ed40018000), (unpackWindows 7 3 5 0x1b6ec07d800f6eda7db40038000), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16470914) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079873855470) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770310244034) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 14139985077
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8f0fe0c3f400f203fc8fffc00304f0fc000c0f0303cff0003d
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffcfffeffff8303ffcff80ffe00ff833fe3cff83ffe
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 14139985097
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010008000123737c8f6dbf401f2deb6fd337cb7adbf401f2000e3b337c80038ec00000000603315800018003e6000060007c8f6dbf4
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf201edb1800075bda9e000001eeaf807c807b6c60000ded4e080000009792be62000f6b40078003dcd00003dd4e080006dbda9e
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071728573869) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e62000163c003b7adee63e6edeb7b9af9bb7adee6000e3db7b98f9b8f6dee6cdf3b6f5b7807cf5bd6decdf3d6f5b7af9b8f6dee6
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfd6f735ef9bf5bdcb7000e01ef35c003edbdcd73e6fb6f72def9bedbdcb7001e000269cf9b807bcb7be6e01ef2dcf9bf5bdcb7
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270751815055) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33535284958) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d6f76de807b6f5a3db40018000), (unpackWindows 9 3 5 0x66f901f37cdcf9bdf313e62003c0038000), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071728573869) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270751815055) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33535284958) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 14335184817
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fe0ff83c300f4cfd00c3c3003040f2
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 14527184817
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc3c330fc0f233f4ffd0ff803dffc00c1fcc0030f0c0330f3c033d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 14655184817
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff403d0cf4cfdf3c3ff000c3c30fcc00c1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f0cfc330fc0c303c833e0ff8cc3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 14719184817
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c100f7cf000c3c30fcc3ff0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c330fc0033ff40f20ff8303
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 14911184817
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20ff83f300f4cfd00c3c300304ffd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 15359184817
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c83fe0fcc03d00c3c300304cfd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 17026384937
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3203cbc03f0300c100c000c303003d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 17026384997
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03cbc0300fc03d30cbc0c00c0c0c0307c32
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 17352784817
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8cfd03f70fdf3f40c1c30400100c3c30c00403d
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333f3bfce30ffc0e0f38ff20fcb3f2ffcb3ce
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 17355984817
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcfd00cbc32c30403d00c3c300304cfd
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fffce30cfc330f3b3ce00380cec338fce
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 17359184817
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2f0c8cfdf3f40f203f70c100f7c3000c0c3003070fd
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03ffc3330ff0ffff3b3ce3f3bc0effc8c0e0f3b033
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 17368784817
noncomputable def c646tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16fd9ce635d800cfd58d4e000fa9635d8003ea5dd76000fa940005bf620100080001636bb4800018000000000602a7480001800000000c8040005bf6711
noncomputable def c646tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x236fdbf54048dbf6fd503a2cfdbf5635db3f6fd5dd76cfdbf5775d8fb6fd50022cfdbf540e88fb6fd500223edbf540488fb6fd58d763edbf54048b3f6fd5
noncomputable def c646tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804669988821) c646tlll c646tllr
noncomputable def c646tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1316fda7f40ec5bf69fd03b03eda7f404c33f69fd03b0cfda7f40027edfc59001dfb7f16400276dfc598d776fdbf5775ddbf6fd5001ddb7f16404c0fb69fd
noncomputable def c646tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9fb7ed180077edfb460009db7ed1800776dfb460001fb7ed19d1a807db1eaeea00036c811a807db1eaeea0001838000000b892246a01f6c7800076dfb46
noncomputable def c646tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75833017218) c646tlrl c646tlrr
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62507675605) c646tll c646tlr
noncomputable def c646trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaeebfb7f76800276d38e2aeebdb7f76891afedfdda746bfb7f76abba819fdda246bdb7f76891a819fdda746a01f776abba807ddda746a067f769d1af6dfdda
noncomputable def c646trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46bdb7edb891af6dfb6e246a067edb9d1a819fb6eaeea067edb9d1a807db6eaeea01f6db811a807db6e0009fb4e3880077ed38e2246a01f6db811a819fb6e
noncomputable def c646trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003646690) c646trll c646trlr
noncomputable def c646trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x122cfdab3c0e8b3f6acf00220002abc0488fb6acf03a23edab3ebbafedfb6e8d4e000120c91afedfb6eaeebdb7edb811afedfb6e746bfb7edbb75d8000483
noncomputable def c646trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x235ddbf6affdd776fdabff75d8fb6aff8d76cfdabff75db3f6aff8d760032bff75d800caff03a36fdab3e35d8003af7dd76000ebde35d8fb6aff
noncomputable def c646trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19558001359) c646trrl c646trrr
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000103013230) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 625589345754) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3f6ff6df033e01f6dfb33f61f6c00300018000), (unpackWindows 13 3 5 0x6ebb8d775dd5d1a9235046a07440488011001d1a9c0020000), c646t⟩
theorem c646tlll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlll.values = true := by
  decide +kernel
theorem c646tllr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tllr.values = true := by
  decide +kernel
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804669988821) c646tlll c646tllr (by decide +kernel) c646tlll_closed c646tllr_closed
theorem c646tlrl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlrl.values = true := by
  decide +kernel
theorem c646tlrr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlrr.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75833017218) c646tlrl c646tlrr (by decide +kernel) c646tlrl_closed c646tlrr_closed
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62507675605) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trll.values = true := by
  decide +kernel
theorem c646trlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trlr.values = true := by
  decide +kernel
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003646690) c646trll c646trlr (by decide +kernel) c646trll_closed c646trlr_closed
theorem c646trrl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trrl.values = true := by
  decide +kernel
theorem c646trrr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trrr.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19558001359) c646trrl c646trrr (by decide +kernel) c646trrl_closed c646trrr_closed
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000103013230) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 625589345754) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 17375184817
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc83f23fc8cf2f0c80f2f3cbcfd00f4cfd3fc0030f0c0cf003043fd
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffc330cccfcef3383ceff3bc3f
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 17384784817
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fcffe03c83fefff8cfdf3f40c100c3c3000f7c32
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 17387984817
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 17391184817
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffffe0ff8ffef0cc0f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 17400784817
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd0f0403d00c3c3003040fd
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef0ccc3ff3f83fe03c83f2f0f8ffe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 17403984817
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f7c3203c803d00c3c300304cfd
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0ccc3f33fcffe33fbcfe0ffbffe
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 17407184817
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbf0fd3c0c8003d000c3f03000304f0fd
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc303f3cffbf3fefc0cc0fff
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 17666384937
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323f0c8003d3ff3000c1030f4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3fff3cff3f3fffcff333ffccff0333fcc800f2ff0cff0f3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 17666384997
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf2f0cfc3f03c803df0cbccc00c0ccc0304cf2
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 18306384937
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0c100c000c303003d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 18306384957
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc030304030303003d
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 18306384997
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc003300fc03030403d00c000c30300f2
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 18306385137
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fcbc0303f43fd03c8c3f
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 18306385197
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c3c03040f2
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 18389584817
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0cef00fcc33cf4c3d0cf40c100c033000f40f2
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 18632784817
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f40f200f40fd00c3c3003070fd
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fffceffc83ce3f3bc33
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 18635984817
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbcfd00c80f2c30403d00c3c300304cfd
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff38c33f0cf3ce033b0ce0f38fce
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 18639184817
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfdf3f70c100c3c30030403d
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffce0f3b3ce3f3bc33
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 18664784817
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f0ff8ffefff8cfdf3f40c100c3c3000f40f2
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 18667984817
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffffef0cc3fe33fbcfe3ff80f2f3f7c3200f4030f0c00c133f7c3e
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 18671184817
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0ccffefff8c3f03c8cfdf3f40c100c3c3000f43fe
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 18680784817
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd0f0403d00c3c3003040fd
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc330fc83fe3ff8c3f
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 18683984817
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fef3f40f20fc803d00c3c300304cfd
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffffbc3330fccff
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 18687184817
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fe3c0cc00f20cff8f3fe000f4f0fd000c3f03000307f0fd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff0c0fff03f3c3fcf3ff
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 18946384937
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30cf40c100f4ccc00c030c3f300f2
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 18946384957
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc03d0cf4fcc00c0ccc03040f2
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 18946384997
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f20ff40f20cf43c100f40fdff303cc3f30ccc00c00f0f3300c1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf30ccff33f3cfc3f
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 18946385137
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff40f20fcbc3f
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 18946385197
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cc03d03cbcfc00c0cfc0304c3f
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 19029584817
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc3cef0cfcf33ff433d33f40c100c033000f40f2
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 20738384977
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332030403d0ff40cc00c0cf03fc03cc
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff03f0fc8cc33f0cc3f
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 20674384997
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83030304030033003d
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 21250384997
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f733d03f703d3f0403d0cf4cc13f300c1333003003c00cc0f303c1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff20ccccf2cff40f20fcbc3f
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 21314384997
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd03c833d0f0403d03f43cc3f300cc00c00f033300c1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc3330fc8ff230fcf3f
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 21378384997
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd03c833d0f0403d03f43cc3f300cc00c00f033300c1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff30ccccf330fcf3f
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 20517585077
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcffefffbc3e03c8c3e0ff8cfd030403d33f0030f0c00fcf3f3cfd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 23755984817
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 23787984817
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f7c3203c803d00c3c300304cfd
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffef0cc3fe03f8cfef3f8ffe
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 25026384897
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c0c30f033ccc
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f200f40fdc3f70f2
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3c0cccf3f3cf3f3
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 25026385097
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcc03d03c8ffc00c0cfc0304c3f
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 79984877
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c00e000c03d00c00cc03040f2
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 102384877
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c03000ccc0333000c000c0303000030c00c
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032c03f40032c00c8003d30f3000c1c030400fd
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3003fb00fe0030cc3f2c03c803f2c0fc8003e
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fc333f0cc3c30c30c03c3c0f0c0fc3
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 105584877
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3c803d03c803e030700130070cc00c00cc00070c1
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 3907184897
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3003c0f2000c0c3030403d00c000c0330032
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 14147184897
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdc304fcc030403d0f330cc3330c0c00c0c3003333cc
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ffcf0f0030f0f3f2c3c83f23fc8fc3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 15427184897
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0cfc3c3c803d03c83c3030700130070cc00c00cc00070c1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 70385037
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfd03c83ce03f00c100c3c3030f003d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 76785037
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f003fc003f300fc0c3f0003c0c0f0f030000c03030fc0c0f03c
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32003c830fdcc3f4f0fd000f400fd30ff000c1c030700fd
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ce30f3b00ce3033803ce0003b000e00fcb03f230fc800ce
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc300f0f03c3ccf3800c3c030cc3c3
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 86385037
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f00fc33f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff383f2fff40f20f383fd33f7cfd00f4ffcfff00c10cf4ffd
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 89585037
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043010304ffc33f3cfc0ff3ffc
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fd0cf4f3dfcf4cfd
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce0fc80ce33383ce
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 92785037
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fcbffd00c8332f3f43fd0cf40fd33f4ffd
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c33c3bf0e303bc0e0c383ce
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 102385037
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefff80f233f7cfd0ff80c133f3cfcf0f0030f0c0c3c03f003d
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 105585037
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfd03c83fe03f00c100c3c3030f003d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 118385037
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0c3f20ff8ffef3f43fd00f40fd33f40f2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 121585037
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c30fc83fe3ff8ffdfff7cfd03f4cfd0ff40f2
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 124785037
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff80f200f4cfdf3f43f2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 70385057
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c0103070fc00c003c03f0001
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0ce30f40f2c3cb0ce
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 73585057
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f2033803d00c00fc0304c3d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 76785057
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1c3f000100c003c03f3001
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3033b0ce03cb0f200380c3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 86385057
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0c33d3cf40f2030403d00c033003f0c3d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 89585057
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203380c100c00fc0c0403d
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 95985057
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f40fc00c00f00fc03fc
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce0c0c0f233f43fd3ff43f2
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 102385057
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007c0103070fc00c0c3c03f0001
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fe30f40f2c3cb0fe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 105585057
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d00c00fc0304c3d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 118385057
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43c100f43fc00c03f003f00c1
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff80f233f43fd3ff43f2
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 121585057
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff80f20ff4ffd0fc80fd00f4c3d030403003f03fc0f04cfd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 124785057
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3f23ff40f203f803d30f43fc00c00fc0304cfd
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 127985057
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d00c00fc0304c3d
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 73585077
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc330380f2c3c83c3c30700103070fc00c00fc000403d
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 79985077
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f003c3c8c0e0f0f0c100f70fc00c00fc03040f2
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 89585077
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e030403003f003d
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 102385077
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefffbc3e03c8c3e0ff8cfd030403d33f0030f0c00fcf3f3cfd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 105585077
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0cc3e03cb0f20f0f0c1f0040c1000403003f30fcc00403d
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 118385077
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e030403003f003d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 121585077
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e03c83f233f803d03f43fc00c00fc03043fd
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 124785077
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0ccfe30f80fe0ff803d03c83fc00c00fc03043f2
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 7747185097
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303cccc0f3000c30300cc30f0
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4fc100f703d03070c1c3f03fccff0cc1
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c723tll c723tlr
noncomputable def c723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c3f2cfc8ff203cb0f203f70fdcff4cf2
noncomputable def c723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3f0cc0f330c3c3cf0cf0f
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trl.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723trr.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 9027185097
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c3030403003f003d
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 15427185097
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc3ff0c3c303cb0f2cf0f0c1f0040c1000403003f30fcc00403d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 20547185097
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c83c3030403003f003d
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 21827185097
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303c83f230fc03d03f43fc00c00fc03043fd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 198384897
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c00e033800300f403200c000c03040f2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c729M : Machine 4 := unpackMachine4 198385037
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c03ce00f0c03f20c3f400f200338003d003f000c1000f000300c0c0f0300c0f000fd
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 198385057
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303380f2c3cb0cec304c01030400100c003cc00403d
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 198385097
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc03033b0ce330f0f2c0c80f2c30403000f00c100f700e
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 1487984817
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03383c300f403003040f2
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 230384857
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb0f203f83c300f40c1c30400100c0c0cc0040f2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 230385037
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefff80fef3f40f20ff803df3f00c1f0f0030f0c0c3c33f0cfd
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 230385057
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0f0fec3c80fe0f0c03d03070c1c00403030f0001f0040f2
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 233584817
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe00f40300304c3d
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1539184877
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c30f0c00f00f403200c000c03040f2
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1539185057
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c0f2c3cb3c3c304c01030400100c003cc00403d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 1539185077
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 4102384817
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00383c300f403003040f2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 14339184837
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f70c1330403d3030ccc00c3030c0300c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c3c8cf20f0cfc3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 14339184857
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0f20f0cfc300f40c1c30400100c0c0cc0040f2
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 14339184897
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0030f0cfc3c3c803d03c80c100c0c0cc304003
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 14339185057
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3c3c83c33f0c03d03070c1c00403030f0001f0040f2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 14339185077
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f20f0c0ff030403d00c0c3cf0f3c32
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 14339185097
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3f00c3c33f0c00303cb0f2c30403030f00c100f7003
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 15638384817
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcf3d03c80ce00f4c3d00c0330030433d
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 15670384817
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f43c100c03f0030403d
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff40f20fc83fe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 707184837
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303cb0f2cfcc0c1c304ccc00c300cf33003d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 5827184857
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f4fcc00c0c3033300c1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033cff203c8cf20fc8033
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 8387184857
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff20fcc0f2c3f73fd33c833d00f703d3f300300cc0ccc030733d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 9667184857
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f0403dc0f430100c0ccc3f300c1
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcccf20ff73fd03c83f2
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 12227184857
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd030403dc0f4ccc00c0cf03fc0fcc
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fcc3f2cff40f233c8ff2
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 21187184857
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f0403dc0f4fcc00c03f033300c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff20fcccf20ff73fd03c83f2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 22467184857
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0ccc3f303c1
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff20fcccf20ff73fd03c83f2
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23747184857
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc80f233c8ff2c3f403dc0f4fcc00c0ccc03073fd
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 710384877
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3c3cb00ecfcf0c100f7ccc00c0ccc03040f2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 713584877
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0f2c03b3f300f40c1c307ccc00c0ccc00040f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 726384877
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0cecf3b00e03c83f2cc3833d030403d333003030c0f303f300fd
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 729584877
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0cccf333001
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf00e00f40f2c3c83f3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 735984877
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fcf3ce30cc333c03b0ce3ff40f20fc83ce
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 745584877
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03e03cb0f20fcf0c130040c100040303333cccc00403d
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 758384877
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c0f80f20fcb0fe00f4fcc0304ff000c0cf033303fd
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 1987184897
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3c3c83f33fcf0c100f7ccc00c0ccc03040f2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3267184897
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcf00fcfcf0f20fccff300f40c1c307ccc00c0ccc00040f2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 5827184897
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2c3f403d03f40f20304fccff30ccc00c0c30f3330c1
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f3ffc8033cfcf00f
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 8387184897
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f303c83f2c03c33d030403d333003030c0f303f300fd
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 9667184897
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0cccf333001
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f300f40f2c3cb3f3
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 10947184897
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3303f0ccfc30330ccc0333c0cccc3333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32cc0c83c3233ff4ccfd30ff43032030f400c1000f733cc0f3333ccccff30c0fd
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f330ccccf33300cc3ff2cffc8cc330cfcb3f32003c80f320cccb33320fccb33f2
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf0333c00cf3033ccccf30c3cc00f3303cc3f3333cc03f333fcccf0f
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 14787184897
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f203f70c100f70fdff33ccc3f30c0c00c0c3033300c1
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff3fcc3f3cfcfff2cfc8ff2c0cfff3
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 16067184897
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcff3ffcc3f303cb0f2cfcf0c130040c100040303333cccc00403d
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 21187184897
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc0f20fcb03f00f4fcc0304ff000c0cf033303fd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 22467184897
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc100f703d0304cc100c0ccc3f303c1
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff0fc8ff2cff40f233c83f3
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 23747184897
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fcff20fcf0ff33c803d03c8fcc00c0ccc03043f2
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 25027184897
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f203f70c100f70fdff33ccc3f33c0c00c0c3033300c1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffff3c0fc3ffcfcfcf30fcf0333fcbff233ccff3
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 710385037
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f4cfcf3f00c1f0f00fc00c3c3030f30fc
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce0fcf3f30f3b3cef3f40f2c3c8fce
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 716785037
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8cfdc30403df3f4cfcf3f0c3c00c3c30f0f00c1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303cf0f3cfcf3ce3f3b0ce00380ce0f3bfce
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 726385037
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f380f20fc8fce3ff7cfd0ff433d030403d33f7ffd
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 729585037
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf43c100f43013ff3ffc0304cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce0338cce0f380f23ff7ffdf3f7f3d03f4cfd0ff43f2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 732785037
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d0cf7ffc33f3cfc3ff00c1
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c780tll c780tlr
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffce03cc3ce3c3bf0e3f3bc0e0038c0e0cc8ffdfff403203c830e
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 742385037
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ffbcfd03c8ffe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 745585037
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fef3f40f23ff80c100f7c3c00c3c3033f0cfd
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 758385037
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0ff40f203f4cfdf3f43f2
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 761585037
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffefff40f2f3f43fd3ff43f2
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 764785037
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc00c3c30f0f3cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f233f7cfd03c83fe
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 710385057
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010307cfc00c303c33f0001
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccccef0f40f2c3cbcce
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 716785057
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3df0f7c0103070c1f3f000100c0c3c33f3001
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0f30fcf3f3333bcce03cb0f2c0380f3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 729585057
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3d03c8cce00f7c3d00c0cfc030433d
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 732785057
noncomputable def c789tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x27ac08e7743eb7a89dd27ac06e7743eb0239dd24ac08e77400900b54d0fac06e7740000000c00025640f1c0097903c724ac06e774
noncomputable def c789tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x8240006d3493e37984124fa1e6105890001b4d2550004cb493e8598419eb7a89dd000000c4010040002c3493d379841
noncomputable def c789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 157536626548) c789tlll c789tllr
noncomputable def c789tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9e07a891e678008e4793d87a891e6481ea24799e001391e4f6008e479ae70008db4f6004e47992001391e648008e479
noncomputable def c789tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x824a1e828609237a0a1ae78de828589287a0a18244de8286b9d37a0a18240008e36b9c00238d6244de828589237a0a1
noncomputable def c789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 105495143309) c789tlrl c789tlrr
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66067244121) c789tll c789tlr
noncomputable def c789trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x278006dd923d8023764802404de563d801b764a48006dd92000a1640980013790260005901c08001e4070200000b3448025ea163e
noncomputable def c789trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9eb7a87a7a7ac08de9e3eb7a87a7a4adea1e9e9e07a87648fac08de9e9e00237648f61ea1d929207a8764a4ac08de9e
noncomputable def c789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 156766887314) c789trll c789trlr
noncomputable def c789trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x24f6ddad8eb9e87a8ae000407240c000b3490324fa1ea2b989287a8ae6248dea2ba09237a8aeae78dea2ba09287a8ae
noncomputable def c789trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xae7a1dae0eb9e376b83624a1dae0e092876b83ae76ddae0d892376b8324fa1dad8d891b76b838246ddae0e092376b83
noncomputable def c789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39698525027) c789trrl c789trrr
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39698540718) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187343282337) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7a8023a1e8de4de01ba1601379059000b000), (unpackWindows 12 2 6 0x9eb92b3ebae78246249e09203d824f009000), c789t⟩
theorem c789tlll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlll.values = true := by
  decide +kernel
theorem c789tllr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tllr.values = true := by
  decide +kernel
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 157536626548) c789tlll c789tllr (by decide +kernel) c789tlll_closed c789tllr_closed
theorem c789tlrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrl.values = true := by
  decide +kernel
theorem c789tlrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlrr.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 105495143309) c789tlrl c789tlrr (by decide +kernel) c789tlrl_closed c789tlrr_closed
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66067244121) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trll_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trll.values = true := by
  decide +kernel
theorem c789trlr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trlr.values = true := by
  decide +kernel
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 156766887314) c789trll c789trlr (by decide +kernel) c789trll_closed c789trlr_closed
theorem c789trrl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrl.values = true := by
  decide +kernel
theorem c789trrr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trrr.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39698525027) c789trrl c789trrr (by decide +kernel) c789trrl_closed c789trrr_closed
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39698540718) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187343282337) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 742385057
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007c010307cfc00c3c3c33f0001
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfef0f40f2c3cbcfe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 745585057
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f803d00c0cfc0307c3d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 758385057
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c100f7c3d0ff0ffc00c03f033f00c1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffefff40f2f3f43fd3ff43f2
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 761585057
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbffd03c8cfef3f403df0f4ffc00c0cfc03043fd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 764785057
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f80f20fc83fef3f403df0f4ffc00c0cfc0307ffd
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 713585077
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f0380f2c3c83f3c3070010307cfc00c0cfc000403d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 729585077
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2f0380ce030403d00c0cfc0c04c3d
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 742385077
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff80f2f0f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 745585077
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc3e03cb0f20fcf0c1f0040c1000403033f3cfcc00403d
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 758385077
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303cbc3e030403033f003d
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 761585077
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d03f40c100c0cfc3ff03c1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fefffbc3e3ff40f20fcbcfe
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 764785077
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffe0fc803d03c8ffc00c0cfc0307c3e
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1987185097
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03cbcc1c304cc100f4cfcf3f00fc00c3030c3f00c1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3cff3ffcc3f333cbcf2cfccc0f
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 3267185097
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3fcfff30fcc0f2c3cb3f3c3070010307cfc00c0cfc000403d
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 5827185097
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc80f203f70fdc3cb0c1fff00c1f3f003030c0cfc3ff003d
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033f0cf0f3f00fffcc00fcfcc033c0cc3f33fcfc0f
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 12227185097
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d0cf40fd33f0ffc00c0c303cc00c1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 16067185097
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcff3ffcc3f303cb0f2cfcf0c1f0040c1000403033f3cfcc00403d
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 21187185097
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f03c83f3030403033f003d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 25027185097
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc03d03c8ffc00c0cfc03043f3
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 774385037
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfd03c83ce03f00c100c3c3030f003d
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 774385057
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1c3f000100c003c03f3001
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf3ce3f383f3033b0cef3f40f2c3c83ce
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8479984817
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3304fc100c0330030403d
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f383330fcccf2cff4ffd03c8ff2
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 21279984817
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f403dc0f40fd33043c100c03f00304fc1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce0ccc3f333c83f2cff4ffd03c8ff2
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 806384837
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7ccc00c300c33300c1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccffec3c83fecffbffe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 806385037
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ffbcfd03c8ffe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 806385057
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd03070c100f4001c004cfc00c3c3cf3f3c01
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff83f3cfcc3fecff8cfe03cb0f2f3f8ffe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 806385077
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff80f2f0f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 838384837
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcc03d03c80c100c300cc3070f2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 838384857
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccccef33b3f303cb0c100f400100c300c03070f2
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 838384937
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380f20cf40fd0fc80c1c3333ccc03003030c0f30cc3003d
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 838384957
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c01030700100c300c0004c01
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce03cb0f233383f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 838385057
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccec3c8cce0fcc03d03070c1c004030c0f000130040f2
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 838385137
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83fd03c8cce03070fccff0ff000c0cf0c0f003d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 8521584817
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfce0fccff203c8cf2333b0fd0cf733d00f40300cc00c1c0f73fd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 21321584817
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f43c100c03f0030403d
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce0fccff203c8cf20fc8cce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 2127984817
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f3f3383f33fcc0f2c3cb0c100c00c100f4cce
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 8527984817
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f33338fcec03c0f20cf40fd030403030c0f3000f43f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 21327984817
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcccce3f3b03f03c803d0ff4ff000c0cf003043f2
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 870384857
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3fb0f233f83f300f40c1c30400100c3c0cc0040f2
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 870384937
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300f40f233fbc0c00c000c30300c1
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 870384957
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe030403d00c0c0cf030c3d
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 870384977
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300c13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f33cf8cfe0ff83f230f8ffd33f43fd03c833e
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 870385037
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33fbcfd03c83fe00f7cfc0307c3c00c3c3033f0cfd
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 870385057
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfec3c8cfe0fcc03d03070c1c004030f0f0001f0040f2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 870385137
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff80f200f40fd0ff43f2
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 870385157
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7ffc0307cfc00c3c3c33f0ffc
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f20ff4ffd03c8cfe
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 870385177
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfe0304030f0f003d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 873584817
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfe00f40300307c3d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 886385037
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfe0ff8ffe0ff40f203f4cfdf3f43f2
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 2179184937
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0f20cf40fd0fc80c1c3333ccc03003030c0f30cc3003d
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 2179185057
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c3c83f33fcc03d03070c1c004030c0f000130040f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 2179185077
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803d30c80c100c003cc0f30c1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fff30fcf3f33fcc0cf
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 2179185137
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83fd03c83f303070fccff0ff000c0cf0c0f003d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 4742384817
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcc0f2c3cb0c100c00c100f700e
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 4758384817
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0cec03b30ecf380f20cf40fd030403030c0f3000f43f2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 4790384817
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb03ec3f83f303c803d0ff4ff000c0cf003043f2
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 8579184997
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03d0cf40f2f03030c00c000c30300c1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ff3cc3f3f0ccf33fccc00f
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 8579185057
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0403dc0f40c100c03300cf0cc1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3ccf2c3f73fd03c8ff2
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14979184837
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03cbcc1c304cc100f4cccf33300c00c3030f0300c1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f333cbcf2cfcccff
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 14979184857
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcf0f20fccff300f40c1c30400100c3c0cc0040f2
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 14979184897
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0cc3f33fcf03303cb0f2c304030f0300c100f4c33
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 14979184937
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00f40f20fcfc0c00c000c30300c1
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14979185057
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c3c83f33fcc03d03070c1c004030f0f0001f0040f2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 14979185077
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03c83f333fc03d00c3c3c0307c32
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 14979185097
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc03d00c3c3c03040f2
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14979185137
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc0f200f40fd0ff43f2
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14979185197
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03c83f30304030f0f003d
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 21379184997
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff40f200f433d03f4fcc0304ccc00c00f00f303c1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3f0ccccf30fcc33f
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
