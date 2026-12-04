import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c0M : Machine 4 := unpackMachine4 755864477
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc3c1033400200300cc00c0c3003c00c1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1984688477
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 3264688477
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c00020330400cd00308030c000040330000c030300003000c1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 4544688477
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 5824688477
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 8384688477
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 9664688477
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c00020330400cd00308030c000040330000c030300003000c1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 10944688477
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 12224688477
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc000f00334000200308030c003040330000c03030000300cc1
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 14784688477
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00334000200308030c003040330000c03030000300cc1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 16064688477
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300100307030c30030030c30c33033030cc03030000c0c03000cc0000c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000fc00c20000b0002c03083cc1003370cc10c3040cc13330700cd
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 17344688477
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd0033400c103304c0cd000303330cccc33030000c0303000cc0030c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc0033300ccc03f0f30b30c20330800c20c00b30020c30b3cc2
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 18624688477
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f000cc30330000800cd0c33400c200304000c00c30f030000c0303000cc00cc1
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 22464688477
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00334000200308030c003040330000c03030000300cc1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 23744688477
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00334000200308030c003040330000c03030000300cc1
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 25024688477
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103304c30c00c33030c00304c330000300330000c03030c0cc0300c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3000ff0033c03080033003cc00023000800cd333043cc1c033400c2
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 707896477
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 711096477
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0cd03043c100080cc00040f000c0c300030301
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 714296477
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 717496477
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 723896477
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 727096477
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0cd03043c100080cc00040f000c0c300030301
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 730296477
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 733496477
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 739896477
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 743096477
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0730103330cc30070f00030c3000c303003c300c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0cdc3340020f073c103070c13304fc1
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 746296477
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070cc0c07301c3c000c00c0c3003c00cc
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0200f803303370cd0f073c13f04002
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 755896477
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 759096477
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 765496477
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c330301cc0400c30300f000c0c30c3c00cc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00200f803303370cd0f073c13f04002
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 704704477
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303cf302c0083023c0b0cdc3040cd303003030c000c0304002
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 755944477
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f803303f400200f80cc03040f000c0c3000303c1
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 707968477
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3803300380fd00080ce03040cc0f303f000c0c3000303c1
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 711168477
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103303cc00043f000c0c3003c000c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0ce0f3800200f40fd0ff400e
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 714368477
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3803300380fd00080ce03040cc0f303f000c0c3000303c1
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 727168477
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0ce0f3800203043c103f400e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 730368477
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c03330cccfc0ff000c0c300fc000c
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdcf04fc103f70c1cf30fcc03043c1
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ecc08f020038c02cff4002c008302
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc033c3383cecf3b033
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 733568477
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f303f000c0c3033c0ff0
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc00e03f43fd00080ce
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 739968477
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03f803ec0fb0fe00083fdcff40fdcf04fc1c3f7002
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 743168477
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c130040c10f300ccc3333cc00333f03fc0c3000c30300fc300c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303f83fe000b3fd3ff403e33f40fdc3f4fc10f073c130f43fd
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 746368477
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3000c03330cccfc0ff000c0c300fc3ff0
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcf04fc1ff070c13f33fcc03043c1
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc0200f8c3efff40020ff73fd3ff4c02
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 755968477
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303f83fe00083c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 759168477
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff803300f80fd00080fe03040cc0f303f000c0c3000303c1
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 765568477
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc33000c3033c0ccfc0ff000c0c300fc3ff0
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c13f33fccf3303cccf300c1
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb00200fb03e3ff7ffdc3f43fdcff4002
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff803303cfcf3
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 707976477
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 711176477
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c103f4002033000100c0c3000300c1
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 714376477
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 717576477
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 723976477
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 727176477
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c103f4002033000100c0c3000300c1
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 730376477
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 733576477
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 739976477
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000803e03300c100c0c3000303c1
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 743176477
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103330cc300400c00c303030c300c
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f400200f8fc133043c1cf040fd
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 746376477
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040cc00c0c3000330cc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e00cc0023f040fdc3f4c02
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 755976477
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc3c103f400200300cc00c0c3003c00c1
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 759176477
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000803e03300c100c0c3000303c1
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 765576477
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3300c1c304c0c00c0c3000300cc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300f803303cc0023f040fdc3f7002
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1984784477
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00083c200cc0c100c0c3000300fd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3264784477
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c200080c200cc0c100f400c00c0c3000040fd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 5824784477
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03040fd00c0c300030002
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 8384784477
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf00f08000200308003303304030c003040330000c030300003000fd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 10944784477
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f400230300c100c0c3000330c1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c0f3c3cc0cfcf08fc2cc08f020f08033
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14784784477
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303ff3c2c0083c23f0b0fdc3040fd303003030c000c0304002
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 707992477
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033000b00e0fcc0fd03070c1333003030c000cf3330fd
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 711192477
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010304ccc00c0c300033ccc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c3f4002c0383f3
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 714392477
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033000b00e0fcc0fd03070c1333003030c000cf3330fd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 717592477
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033000b00e0fcc0fd03070c1333003030c000cf3330fd
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 723992477
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc002c03803333300c100c0c3000300fd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 727192477
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c307ccc3007c01003300c00c303030c0ccc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3000b00ef3040fdc3f4033
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 730392477
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033300bc02c03b033
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 739992477
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033000b03e0fcc0fd03070c1333003030c000cf3330fd
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 743192477
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307ccc30040c1003300c00c303030c0ccc
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3000b03ef3040fdc3f4033
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 746392477
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300b03e00cc3f3
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 755992477
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe00cf03e0ff4002c3f80c13330fcc3fc003030c0cf000300fd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 759192477
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3300c1c30700c00c0c300030ccc
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf03e03f70fd0008033
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 765592477
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf030ccc00c0c300033ccc
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c00b03e00cfcf3
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1027840477
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1031040477
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c1000800e033000100c00f000300c1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1034240477
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1037440477
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1043840477
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1047040477
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c1000800e033000100c00f000300c1
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1050240477
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1053440477
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1059848477
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc3c1033400200300cc00c0c3003c00c1
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1059856477
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e00cc0cd0f0400d00080cc00040f000c0c3000300c1
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1059864477
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc3c1033400200300cc00c0c3003c00c1
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1059896477
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1059904477
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ff00030c0cc3c03f000c0c3003c33f0
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04fcc33303cccf300c1
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0c0b3023c08002c3343cdcf37002
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf3fe03fb0fe0ff8033
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 1059912477
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0333033f00ffc0000c0c3c00cf0000c03030003c03cf0
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc033e03cf8003303f34000200f0400cd00f34003e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1059928477
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc130300ccc3330f000c0c3003c000c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33000b00200f80fd0f073c13f070fd
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1059936477
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c103330ccf0070f00030c3000c303003c300c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0fdc3f40023f07fc1f3043c1cf04c3d
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1059944477
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3ef0f800233f7cfd00f83c103300c103c003030c3c3000300fd
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1059968477
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3073cc3f30ccc03330cc0f3000ccfc0ff0c3c003030c00f00fc0c0c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fe00fb03ec3f80020ff73fd03f43c1cf04fc1c3f7002
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1059976477
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc3c103f400200300cc00c0c3003c00c1
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1059992477
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff000330f000c0c3003c03f0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3073ccc330ccc0f30fcc
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8002c0083fd3f040fdc3f73fd
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8033
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1063040477
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0300ccc3330f000c303003c000c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00200fb3c1c304cc10f04fc1
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1066248477
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccc020f3400200f80cc0304cf000c00f000303c1
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1066256477
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03e00cc00203343cd30083c100040c1003003003c0cf0033000d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1066264477
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c1c3300c10f07cf000330f000c00f033c00cc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc0fe00f8c3ec3f80023008fcd0f373cdff37c02
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1066328477
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3070cc33300c133c000c00c00f0c3c00cc
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03ec0f8033cff4002cf04fc10ff4c02
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1066336477
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1c304cc1f0040ccc3300c10030cf0f3c00f000c3030c3c300c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303300f80330008ffdfff4c020ff4cfdf3f7fc1cf04fc1f0f73fd
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1066344477
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c10f043fdf3c000c00c00f033c00cc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333fbcfe00cc03e0008c02f00bc3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1066368477
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13f33fccc3303cccf300c1
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc0200f8c3efff40020ff73fd3ff4c02
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1066376477
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00083fd03043c13ff400c0330cf000c00f0f3c03cc
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0330ff8ffefff80fe33f8c3ef00803ef0fbcfe
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1069440477
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00200f803303300c100c00f000303c1
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1075840477
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200f80cc00c00f000300c1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1079040477
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200f80cc00c00f000300c1
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 3642240477
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00080c200f8001030400c00c00f003303c1
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 16442240477
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c200f80333f0400233043c1cf040c2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1085440477
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f303f800200f83fe03040cc0f303f000c00f000303c1
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 15232688477
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00334000200308030c003040330000c03030000300cc1
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 15232704477
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334002c0080c1c30400c00c0c3030300cd
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cc03fcf08fc2030b0c20f08033
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 15232712477
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0003000c10033433f0000c030300c3c03ff0
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03ccc003f00cfc00330000800c2033080333
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 15232784477
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f4c0c00c0c3000300c1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cc03f03ff3c2030b0c20f08fc2
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 19091840477
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0030800ce000cc00c103304000c000c0033000c300002
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 19095040477
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003800203080ce03040010c0400c00c00f003303c1
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 19123840477
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03330cc0fe030803e0ff83c10f300c1003003003c03f00330002
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 19127040477
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00f80fe00cc3c100080cc00c000c03040c2
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 21639040477
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c20038001030400c00c00f003303c1
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 21671040477
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c200f80333f0400233043c1cf040c2
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 705488477
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30ff00030f3000c0c300cc0cf0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c200cc30203343cd00080c2
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 718296477
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00080cc0c040f000c0c3000300c1
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 718376477
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd000800e03300c100c0c3000303c1
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 708792477
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000b00e00cc3f3
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 711992477
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00040c1c304ccc00c0c300033ccc
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000b00e00cc3f3
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 715192477
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000b00e00cc3f3
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 718392477
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000b00e00cc3f3
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 724792477
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc002c03803333300c100c0c3000300fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 727992477
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c307ccc3007c01003300c00c303030c0ccc
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f3000b00ef3040fdc3f4033
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 740792477
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033000b03e00cc3f3
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 743992477
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13307ccc30040c1003300c00c303030c0ccc
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0f803303f70fd000b033
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 756792477
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe00cf03e0ff4002c3f80c13330fcc3fc003030c0cf000300fd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 759992477
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c030ccc00c0c300033ccc
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033c3f4002c0fb033
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 14913488477
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f3400c0c300c13cc0cf000c0c300cc0ff0
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcfc200cc3330308cc230083023c083c2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 21319840477
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0008c020038001030400c00c00f003303c1
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 21326240477
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002300800e03300c100c00f000303c1
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 21355040477
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002300803e03300c100c00f000303c1
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 21358240477
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f00cfc0200f8c3300080c10f0400c00c00f00330c02
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 25159840477
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800230080c100c000cc0070c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300cf03303cccf3
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 25191840477
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c13307cc1c033c0100c303000300c1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03fc0cc0f330fbc3e00cf0f3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1031840477
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c1000800e033000100c00f000300c1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1038240477
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0400200380cc00c00f000300c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1060704477
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1003300ccc0003033f00ffc00c0c0c3c03f30003c03c30000c030300ccc03cf0
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3300cf8003e030f80f3e00c0800020300803cd003340ccd03f340f02
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1060712477
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cc0030c0c0c330f033c0f3000c0c3003c0ff0
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3343c1cf04fc13f300c133303cccf330c1
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb0c20f0b3c20c0b302cf34002c0080c2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1060784477
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x304000c003300ccc033c033f0000c03030003c03ff0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33000f80f3e000cc03c2003f40ffd000080fc2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1060792477
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc33f03fc30f000c0c3003c0cf0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f300c1c3043cc03330cc33333cc
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e000b00200f83fd3f040fdc3f73fd
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330cc3f3cfcc033c3f83fecffb033
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1063904477
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c03030cc0c000303cf030fc0c00c303c000f0c03c0cc30000c0c03033cc030f0
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303c10f30403c1c03043f010030430c10c004cccc30f300cccc0330c0ccc33303c01
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303c2c3c08cf02c300b0002030080f02c0f343f0d00f34300d0cf043fc10f0340002
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33330cc3c33030cf0033300cf0c33c33fb0f3ec03fb0c3ec00f80c3e03cf80033
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xccc00), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1063912477
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c00cf0c33c0ccf0c03c0c0f0000c0c030003c030f0
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1c3330cccc0c004c0cc3003000ccc03300ccc
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200f3703cd00008c3c10c30403c1c0f0433c1
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cc0f33c3ccc0033c00f80f3ec3cfb0033
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1063984477
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cc0033300cc00030ccf00f3c0c00c033c0c0f00c3c000f0000c0c030c03c30cf0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff04303d30f0403c1c0f0433c1c0304300100304c3ccc3330cccc33f3030c1
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3ec00f80f3e33f080fc2c3f08003e0000833fd0fff403fd0c3f43cfdc0ff70002
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc3f3303ccf0033300cf0f33c3ffb03fe03ffb0cfec03f80cfe00ff80033
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 2347040477
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 3627040477
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0008c0200f8001030400c00c00f003303c1
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 4907040477
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 6187040477
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 8747040477
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10027040477
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0008c0200f8001030400c00c00f003303c1
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 11307040477
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 12587040477
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002300803e03300c100c00f000303c1
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21547040477
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002300803e03300c100c00f000303c1
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 22827040477
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc002300803e03300c100c00f000303c1
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 24107040477
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203043c1000830c00c00f000300cc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e3c080c2330833e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 25387040477
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fbc3e03f803e300bc0230f83c10f300c1003003003c03f00330002
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fcfffe0ff8ffe00ccc3f
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1070240477
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00200f803303300c100c00f000303c1
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1038584477
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c1033403200300cc00c0c3003c00c1
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1182584477
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0c00c0c300033c0c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cccf2c0c80f2c3cbcf2
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1214584477
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203040cd00c8ccc00c0c300030fcc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec0fb0fe0ff80f3
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 12673792477
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0c00c0c300033c0c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cccf2c0c80f2c3cbcf2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 20488192477
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803f0f040cd00c80cc00040f000c0c3000300c1
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 20520192477
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300700c03330cc03c30f000c303030c000c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cd00c803ecf04fc1c304cc10f040cd
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 24705792477
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303340cc100337330c00c30330c00304300ccccc0000c00cc000300c0c330300ccc3300c
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033fc00fc033f3330cc0c30330c003f333c8c0f2033c8c032333340032003c800c3
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1808477
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33330c0c033300c00c303330cccc33030000c0303000cc0000c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf2333c8c032003c8c0f203334cccd0330400cd303340032
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 78616477
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 142616477
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0cd03043c100c80cc00040f000c0c300030301
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 206616477
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 270616477
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 398616477
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 462616477
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000c0cd03043c100c80cc00040f000c0c300030301
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 526616477
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 590616477
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 718616477
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 782616477
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0730103330cc30070f00030c3000c303003c300c
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cdc3340320f073c103070c13304fc1
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 846616477
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c03000f0c03c0c0f03c0c00330000c03030cc0c30330
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c04cc0100c070301303300c01c0c3000ccc03330c01
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30dc0c3703c130f0433c1c3304ccc10030700c10330403c1
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f20003b000e000c8c032c0334c0cd0c3343032
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 910616477
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300380cd00c803303040cc0c040f000c0c3000303c1
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1038616477
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1102616477
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1166616477
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c330301cc0400c30300f000c0c30c3c00cc
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cf03203cb0f203370cd0f073c13f04032
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1230616477
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f30003800cd000c800330030400cc00c0400f0000c030300003003c1
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 286616477
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 542616477
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 606616477
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 926616477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300380cd00c803303040cc0c040f000c0c3000303c1
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1182616477
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c1fc040c1cc070cc0c04f01f03000c30300f000c0c30c3c00cc
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f3cb0f233c800ec0cb0cd00cbfc1cf04fc103340f2
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1246616477
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3003cc03f30003800cd000c800330030400cc00c0400f0000c030300003003c1
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 110616477
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc0700c03330cc03c30f000c303030c000c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c0cdc3340320f073c103070c13304fc1
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 174616477
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070ccc004301c3c000c00c0c3003c00cc
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0cd00c803ecf04fc103070c10f040cd
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 238616477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070cc0c07301c3c000c00c0c3003c00cc
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c032c0c803e3f040cdc3043c1cf070cd
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 302616477
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070cc0c07301c3c000c00c0c3003c00cc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03e000f00303370cd0f073c13f04032
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 430616477
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 494616477
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c0303343c100340320c040cc00040f000c0c3000300c1
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 558616477
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 750616477
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c03000f0c03c0c0f03c0c00330000c03030cc0c30330
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c04cc0100c070301303300c01c0c3000ccc03330c01
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3703c130f0433c1c3304ccc10030700c10330403c1
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc00f2000fb003e0c33400320033700cd30334c032
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 814616477
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07c0103330cc0c070f00030c3000c303003c300c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cf0cdff040cd00c83c1cf04cc103070c1f304fc1
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 942616477
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc0320f040cd00f80cc0c040f000c0c3000300c1
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1070616477
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1134616477
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 574616477
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0400c03303cc33c03f000c0c3003c0ff0
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe0ff80c300c83320f040cd0f3403e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 638616477
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff0033c03cf000fc03f30003c03c30000c030300ccc030f0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c103f04030103c0400c10333003cc000300c0c003300fcc
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33e03cf80f32000f80c3e000c80c320333403cd03f340332
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0c0f030030c0cc30000c0c03033f803fe03ff80303
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1214616477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10f30fcc0c0400c03300f000c0c300fc0ccc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff80f333cc0fec3f803e00c83f2c0f83fe
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1278616477
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040cc0f303f000c0c3003c000c
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc03e0f040cd00c80fe
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 69032477
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 72232477
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x383030f040cd00c80cc00040f000c0c3000300c1
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c212M : Machine 4 := unpackMachine4 75432477
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 78632477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303033403200380cc03040f000c0c3000303c1
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 85032477
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 88232477
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x383030f040cd00c80cc00040f000c0c3000300c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 91432477
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 94632477
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303033403200380cc03040f000c0c3000303c1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 101032477
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 104232477
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01030700c03330cc03c30f000c303030c000c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c03200f83033f040cd33043c1cf070cd
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 110632477
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c03330cc03c30f000c303030c000c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c03e300c30303370cd0f073c13f04032
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 117032477
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 120232477
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 123432477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f040ccc3300c1c3c000c00c0c3003c0c0c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0f200f830300cb0323f040cdc3340f2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 126632477
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c3033403200f80cc03040f000c0c3000303c1
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 129832477
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030334032003003030c00c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 193832477
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30303c8032c0cb0f203340c1c30400c00c0c3030330cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1537832477
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2817832477
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320c0c0c300040c100c0c3000300cd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 4097832477
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 7937832477
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8303030c0c100c0c3000300cd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9217832477
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320c0c0c300040c100c0c3000300cd
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 14337832477
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c8303030c0c100c0c3000300cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15617832477
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30400c00c303030c300c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c3340320c0cf03
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 16897832477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf337c0c0307c3000c0c3000330c1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30c03fccfcf03fc0c30333cbcf2cc0c0c3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22017832477
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c8303030c0c100c0c3000300cd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 23297832477
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc334c0c00c0c3000300c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f30303cb0f20c0cf03
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 385832477
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff00003030f00f3c033f00f0c03330000c03030030c03f30
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30303c0c0c3200cc80f3200f340fcd0030400cd033340032
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 449832477
noncomputable def c238tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x621e01c26a1e87800040c001801c26a0002000040c0000000060088380001807a0e0000601887800040c
noncomputable def c238tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x621e01c1131e87c2709a8001801c113000642709a8001905426a1887c1509a87a1f05426a1887c2709a8
noncomputable def c238tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957767592) c238tlll c238tllr
noncomputable def c238tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3829845e87c27044c0000000c804006427044c00190541131887c15044c7a1f0541131887c27044c
noncomputable def c238tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43d0382a0f40004e136310310382a0f40000e1363143d0000e0740002a0a631000138298c40002a13631
noncomputable def c238tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18253625373) c238tlrl c238tlrr
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957766220) c238tll c238tlr
noncomputable def c238trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x311384e0f40c42a1383d43d0a84e0f40c40e1383d43d0a82a0f40c44e0a83d43d1382a0f50f40e1383d
noncomputable def c238trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43d0a829f090f40e0a7c20310a829f090f400037c201100000e090f400003820310000df080c40e0a7c2
noncomputable def c238trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165091747901) c238trll c238trlr
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7a1f09c148c0064270523621f09c148d887c1505237a1e01c148c00641505237a1f054148c00200705230311384df090f44e137c20310a84df090f44e0a7c20310384df090f40e137c243d0a84df098878070523
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52695181250) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52657432637) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1384d5098e1384e105400384e0a541438280018000), (unpackWindows 8 3 5 0x7a1ec43c00621e8031002200020000), c238t⟩
theorem c238tlll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlll.values = true := by
  decide +kernel
theorem c238tllr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tllr.values = true := by
  decide +kernel
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957767592) c238tlll c238tllr (by decide +kernel) c238tlll_closed c238tllr_closed
theorem c238tlrl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlrl.values = true := by
  decide +kernel
theorem c238tlrr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlrr.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18253625373) c238tlrl c238tlrr (by decide +kernel) c238tlrl_closed c238tlrr_closed
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957766220) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trll.values = true := by
  decide +kernel
theorem c238trlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trlr.values = true := by
  decide +kernel
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165091747901) c238trll c238trlr (by decide +kernel) c238trll_closed c238trlr_closed
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52695181250) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52657432637) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 769832477
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf3300c80cdc33433333040c1c30400c00c0c30c033cc1
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 833832477
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfcf2c0c8cf20ccf0cdc3040cdf03003030c000c0304032
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2177832477
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330400c00c303030c300c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c3340320cccf33
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 3457832477
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3040cdc00403030c000c0304032
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 4737832477
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccc03203370cd030403030c000cc307032
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8577832477
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0c00c0c300033c0c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c0c8333cccff33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 9857832477
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f00c833333cc0c1303400c00c0c3000040cd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 16257832477
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1003300c00c303030c3c01
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333c3340320cccf33
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 17537832477
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf337c0c0307c3000c0c3000330c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc33333cbcf2cccccf3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 22657832477
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03040cc1ccc30c30c0cc3000c100c30300ccc0333030000c0303000033030c
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccdc3334f0cd03334cccd0c33700cd303373cc1333043cc10033730cd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccc30f330ccc0333c0ccc3333c33c8c0f2033c800f2000c8c032c03c8ccf2
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc333fc0cfcc33fcccfcf03ffc0ff3cf33c3cc3cf33f3cc033f
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30ccc00), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1029032477
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3030cf00fc0ff03cc00f000c0c300cc30f0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04fcc03070c133303cc3c300ccc3333cc
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf38333cc380ce003b00e0c3b0ce
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1032232477
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000c0fc0ff030300f0c3c033000c0c303cc0cf0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04fcc00043ccc330ccccf30301
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3cd00cb0cd0c340cd0f37032
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf3300cf0330ccf0ce0f3b30ec03830e033b3ce
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1035432477
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff00030c0c03c30f000c0c303cc0cf0
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cf30fccc330ccc0f300c1
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c3343cdcf34332
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce0ccf333033b0cec03830ecc383ce
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1045032477
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc3c0cf03fc33303cc0c3000c30300cc00f0
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83cdcf340cdcf04fc1c334032
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf330f3b3ce0ccf30e033b00ecfc800e0c3b0ce
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1048232477
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83cdcf3703203373c13f04cc103070c10f070cd
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33cf3b0ce0f38333cc3b00e0c3b3f2c3c83f200380ce
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1051432477
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc000e00c380032003340ccd030c800c1003300ccc033c000300c0c033300003003c1
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1054632477
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cc0030c0c0c330f033c0f3000c0c3003c0ff0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3343c1cf04fc13f300c133303cccf330c1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b0f20fcb3f20ccb332cf34032c0c80f2
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330f3b3cecc380cec338033
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1061032477
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff00030c0c03c30f000c0c303cc0cf0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cf30fccc330ccc0f300c1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c3343cdcf34332
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3fe0ccf33303fb0fec0f833eccf83fe
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1064232477
noncomputable def c257tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0c33c0ccf00f3c33030000c0c0300c0c00cf0
noncomputable def c257tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cccc30cf0c0fc30c30c30030300ccc030330c
noncomputable def c257tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c257tlll c257tllr
noncomputable def c257tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccc3330cccc0f33330ccc0330c0cc0c3300ccc
noncomputable def c257tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf043cc1cf30430c1cc00400c1c030730c1
noncomputable def c257tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c257tlrl c257tlrr
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c257tll c257tlr
noncomputable def c257trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd3033403cdc0f3400cd30f0433c1ccf0700cd
noncomputable def c257trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8ccf2c0fc8c0f2c00c8c032c03cb0cf2
noncomputable def c257trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c257trll c257trlr
noncomputable def c257trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303cfb0f3e33cfb033ec00f8c03e00cf8c33e
noncomputable def c257trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccc0f3330ccc3333ccccf0f33
noncomputable def c257trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c257trrl c257trrr
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c257t⟩
theorem c257tlll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlll.values = true := by
  decide +kernel
theorem c257tllr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tllr.values = true := by
  decide +kernel
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c257tlll c257tllr (by decide +kernel) c257tlll_closed c257tllr_closed
theorem c257tlrl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlrl.values = true := by
  decide +kernel
theorem c257tlrr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlrr.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c257tlrl c257tlrr (by decide +kernel) c257tlrl_closed c257tlrr_closed
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trll.values = true := by
  decide +kernel
theorem c257trlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trlr.values = true := by
  decide +kernel
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c257trll c257trlr (by decide +kernel) c257trll_closed c257trlr_closed
theorem c257trrl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trrl.values = true := by
  decide +kernel
theorem c257trrr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trrr.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c257trrl c257trrr (by decide +kernel) c257trrl_closed c257trrr_closed
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1067432477
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804000496d2010008392d0d088a8e4b83cac2a392e0f1157800040c855e0001031e838000180000000006008838000180000800010300000e4b690
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x115780725a3855e01c968c88a80037caac2a000df2800200725a3011001caab91580072aaeabd0000e4740440000382abd00000e0a1580072aae
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18253625629) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe4392c0018000), (unpackWindows 10 3 5 0x2b0a911585608ac2157a2afabd002200020000), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18253625629) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1077032477
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04fcc03070c133303cc3c300ccc3333cc
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1080232477
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c003300c30330f033c0f3000c0c3003c0ff0
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10f333cc03330cc3330fcc
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1083432477
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c103333330c00330cccccc030000c0c0333030000c03030033c0330c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf033e000f8033e00cccc0f2033c8c032303340032003c8ccf2
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1086632477
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccf803e0fcb3f2c0fb33203cb032cf340320ccb0f2
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3333ccf3fec3f83fe0ccc0f3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1089832477
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330400cd0cc33330c00304300ccc0333030000c0303000030030c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0cf2333c80333300c800f203334cccd000c8c0f2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1157032477
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e33cbcf20fcb33203cb032cf340320ccb0f2
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33cf38333ccccccef3380ce0c3b30ec3383ce
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1160232477
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3c33f0cf03000c303030c0fc00f033c033000c0c303cc0ff0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0c3400dc03730d0f040c1c3040010f30fcc0c073c1
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03830ecfcbcf20fc800ec3cb33203cb032cf340320cc8cf2
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc3cecf38cce033b0cef33b033
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1163432477
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34032c3040cd3330fcc03070cd
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3b3f2003b00e33cbcf2ccc80f2c3c83f2
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3383ce033b0ce333b3ce
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1173032477
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc10cc33300c00c33330c000303330cccc33030000c0303000cc0300c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf333333338ccf2033380333303c8c032003c8cccd303340ccd000c80cf2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1176232477
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ce70e8d464045c3a351900088074d3473943a373601150e8dcd800080001031c89800040c0000000060088380001809a0e00006023a9800040c
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739c3a714875340003a1d739d46d94862e751b65210000000c8040440003a1d8b9c01d1191ce50074cf08b9401d33c11340003a1d
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154415204) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44d00000e081170e99729002346d95a40440000382002346e5ca5ce70e99729045c3a71485ce751b97298b9d46e5ca62e70e99729
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ea601d1a8c11d00039d2000801d1a8dc8980746a373903a36d3811d0e8db4e00003a36249ce40074e368b9001d38d9ce400039d2
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3656090911618) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2398486119713) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a340018000), (unpackWindows 13 3 5 0x23a8ea6e44c008822e8b9ce73b5342268739002200020000), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154415204) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3656090911618) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2398486119713) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1182632477
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337330c0030400cd00033300c000c03030cc0c0330c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333333333803330ccccccf2300c8c0f2033c80cce
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1189032477
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3343cdcf370c13330fcc03040cd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ef3c83f2cfcb0f20ccb33203c8cf2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcfe03fb0fe33fb3fe
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1195432477
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307f00c0cc30000c000c03030cc0c3300c
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c8c0f23c3c8c03230337c0cd000cbc032
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c271tll c271tlr
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccc03333f3fbfcfe0cccc3cfe333fbccfefccf8333ecccf8f33e033fb3cfe
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1205032477
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0000c03fc033f0ccfc03ff0cf3c330f00f3c33030000c030300c3c003f0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003373fccccf300fcc0030730cccf3303f0c0cc33330ccfc3003cc
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf8cf3e33fc8ccf230fc8c03e303c80032300c80fcd00f34c3cd33f340cf2
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303cccc3fe03ff8ccfe303f80cfe00ff8cffe
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1208232477
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52943936d51f88800040c001e01cb0d0002000040c0000000060088380001808a0e0000601568800040c
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a9526d5567114000391d529526d5564044000391d529401cadb1ea50072b6c0000000c806d14000391d
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65781685076) c273tll c273tlr
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7e2201c9a8c00200726a355a201c9a8d4ab00038ca52ac3936b180fc0e4dac603f0000e3294ab0072db6c4500000e080000e4d79201100000e09ea50e5b55903d4396d564007c9b5561b4500000e09eab0072db6
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418696439129) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 13 3 5 0x1f852acfc45568800f03d4f5294a56228b45002200020000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65781685076) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418696439129) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1211432477
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030c33c0ff000c0c303cc000c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd0f373cd03070c1f330fccff300cd
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303eccfb3f23fcbff233cbcf2ccc80f2c3c83f2
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfffe0ccf3330ffb3fec3f8cfef3f8ffe
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1214632477
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8c032303c8c0cd0030400cd000c833cc0cc33330c0003000300c0c33030cc0303fcc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcc0ff30ffcc33f3ccccc03f3ccfcc033303ff8cffe333f80ff2303f80cfe30ff83333
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 23070664477
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0c00c0c300033c0c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00fccf2c0c80f2c3cbcf2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 7742664477
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f40cc1003f7330c00c30330c00304300ccccc0000c00cc000300c0c330300ccc3300c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfcccfb303e0ccf800cf333c8c0f2033c8c032333f40032003c8303e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 23064272477
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c3f00c83c103f400e0c040cc00040f000c0c3000300c1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 24449872477
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c83c330fc0c100c0c3000300fd
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 25089872477
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfd3ff40c100c0c3000300fd
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1294688477
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2574688477
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338000f03f0400fd000c803cc0000403f0000c030300003000c1
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3854688477
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 7694688477
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 8974688477
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x338000f03f0400fd000c803cc0000403f0000c030300003000c1
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 10254688477
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce0003c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14094688477
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce000fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 15374688477
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30010030703cc3003003cc30f3303f030fc03030000c0c03000fc0000c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0338003f000cb0032003383fc1003f70fc10c3040fc133f0700fd
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 16654688477
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x338003f000c800fd0c3f4303200304000c00f30f030000c0303000fc00fc1
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21774688477
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce000fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23054688477
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c01cd0d00074db3434722b36cecb1c8a8073b2cadaa01cecb2b6acdb3b2c722a0002cb000200736a0001d36cda82b63800018000000000600883800018000080001032b6a8000b2c
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d5b0e6d9d50390d9b67540e40e6d9d5b56c000e674000366d739456c39b67540000e6d7110110000e676b6acdb36d8adaa01cdb61c8acdb36d80000000c80515b000399d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961324132056) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb56cd9aeb080e4000384e0390d9aeb0915b0e6bac2b56c39aeb0915b366bac2b56c002eb080e4000bac2456c002eb0915b0000382b56cd9b67540440000382b56c0000e080e40e6bac2
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c884db35b7ada136cd6ddc8800735b77220000163eb68000058fada001cd6dc0e4366d84e456cd9b613915b0e6d84eb56c000e1380e40e6d84eb56c39b613ad5b366d84e
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192658745422) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192715803093) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 9 3 5 0x5ab6456d5b55c8a800e039002200020000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961324132056) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192658745422) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192715803093) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 542688477
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff03033f3033c3c3000c0c303cc03f0
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e03cb0f20fc8c320cc80320ff73fdc0cb332
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c00cc030c0c3cecf380ce0c3b30ec338003
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 606688477
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30403cc03f30000c03fc03ff00303003f00c3c03cf00ccc000300c0c03c300fcc033f0
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c0c0300c0c0fce0333803ce0000c0f32030c8033203ff400fd033f403fd000c800ce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1182688477
noncomputable def c294tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300ccc333300fcc03c30000c03030cc0c33c30
noncomputable def c294tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc003f0cc3c03cf0cf3c033f0
noncomputable def c294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c294tlll c294tllr
noncomputable def c294tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0fc333f0ccc330330ccc0300c0ccf033330c
noncomputable def c294tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd003f4c0fd033f400c1ccf300fcccff300fc1
noncomputable def c294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c294tlrl c294tlrr
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c294tll c294tlr
noncomputable def c294trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332030c8cc3200cc8003230ff40ffd33ff4c032
noncomputable def c294trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e33fc8c00e33038ccf233cc8c0f2033c8c3f2
noncomputable def c294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c294trll c294trlr
noncomputable def c294trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303330f380fce33f38ccce00338c0ce0333803ce
noncomputable def c294trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc33330f0cf3c3300ccf3333
noncomputable def c294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c294trrl c294trrr
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c294t⟩
theorem c294tlll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlll.values = true := by
  decide +kernel
theorem c294tllr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tllr.values = true := by
  decide +kernel
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c294tlll c294tllr (by decide +kernel) c294tlll_closed c294tllr_closed
theorem c294tlrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrl.values = true := by
  decide +kernel
theorem c294tlrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrr.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c294tlrl c294tlrr (by decide +kernel) c294tlrl_closed c294tlrr_closed
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trll.values = true := by
  decide +kernel
theorem c294trlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trlr.values = true := by
  decide +kernel
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c294trll c294trlr (by decide +kernel) c294trll_closed c294trlr_closed
theorem c294trrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrl.values = true := by
  decide +kernel
theorem c294trrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrr.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c294trrl c294trrr (by decide +kernel) c294trrl_closed c294trrr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1246688477
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd03f3000c103f04000c000c0303000fc003cc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ccc0cf300fcc0fce003380cce00f380333
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1326688477
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3000c13003003ccc0f3303f030fc03030000c0c03000fc0000c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8300f000cb0032003f83fc1003f70fc10c3040fc133f0700fd
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2606688477
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f30c001c003003ccc0f3303f030fc03030000c3003000fc0000c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8300fc03f40032003f8cfc10ff040fc1c0304c0c1c3f0400fd
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c298M : Machine 4 := unpackMachine4 3886688477
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa33bd6ea1c88d6f5ba8722201ceea22a88073ba872233bd6ea000200736a0001d3bd5a822a380001800000000060088380001800008000103000756f56a0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe40e77ac5445439deb15115000399d5454000e6740005ead7390000000c8040000e6d711001c01cd0d00074ef5434001d5bd50d0044000399d
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381784767400) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe40e778d6445439de3580e400038ce4454000e33951500038ce01100000e09115000038203917adeb151155eb7ac554557adeb155150000382
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c88d6f555f8aa35bd557e2a8807355f72233bd557e2a8cef555f7222000143e2a8800050f03917ade3591155eb78d654557ade359c88807355f
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448761325782) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448761326277) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc73bd6f59dea01cc0018000), (unpackWindows 9 3 5 0x455172220039515222a039002200020000), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381784767400) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448761325782) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448761326277) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 7726688477
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0c03c0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14126688477
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe0c0fc30fd03f0400fd000c8000c00f30f030000c0303000fc000c1
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 15406688477
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0010030703ccf003003ccf0f3303f0f0fc03030000c3c03000fc0000c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8303f000cb0032003f8ffc1003f70fc13c3040fc1f3f0700fd
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 16686688477
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc100f3033ccccf3003f0000c03030fc0c0000c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fcc0fe0c0fcf032003f4f0fd000c800fe
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 21806688477
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0c0fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 23086688477
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0c0fc0fc1003f400320003003cc000c0303000fc000c1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 574688477
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f303f000c0c3033c0ff0
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c33203f43fd00c803e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 638688477
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc100f30000c030300fcc03fc003f00cfc03c30000c030300fcc03ff0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30300c0ffe0000c0f03033f80f32003f80032033f40ffd030c803fe
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 1214688477
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c103f43cc3f300c100300cc00c0c300fc0ccc
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf3fe03cccf303fb0fe0fc803ec0f83fe
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1278688477
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f300f80fd00c80fe03040cc0f303f000c0c3000303c1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 78696477
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 142696477
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c3c103f4032033000100c0c3000300c1
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 206696477
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 270696477
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 398696477
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 462696477
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c3c103f4032033000100c0c3000300c1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 526696477
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 590696477
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 718696477
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd00c800e03300c100c0c3000303c1
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 782696477
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103330cc300400c00c303030c300c
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f40320038fc133043c1cf040fd
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 910696477
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300c800e00cc0c10f0400c00c0c3003300fd
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1038696477
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c103f403200300cc00c0c3003c00c1
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1102696477
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd00c800e03300c100c0c3000303c1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1166696477
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3300c1c304c0c00c0c3000300cc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303cb0f200380323f040fdc3f7032
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1230696477
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0033000c8000e003cc00c100f04000c000c030300033000fd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 286696477
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 542696477
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 606696477
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fd00c800e03300c100c0c3000303c1
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 926696477
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300c800e00cc0c10f0400c00c0c3003300fd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 1182696477
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f07c0c033000c00c0c3030330cc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cccf2f3c800ec0c80f203f70fd00cb0f2
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 1246696477
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0033000c8000e003cc00c100f04000c000c030300033000fd
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 110696477
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc030400c00c303030c300c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03200f80fd0f073c13f070fd
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 174696477
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03200f80fdcf04fc1c3f70c1c0040c1033003030c000cc3303c1
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 238696477
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f03200fb0fd3f040fd00c83c103070c1033003030c000cc3333c1
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 302696477
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040cc00c0c3000330cc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c0323f040fdc3f403e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 430696477
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fd00c803e03300c100c0c3000303c1
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 494696477
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d03f403203300c100c0c3000303c1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 558696477
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fd00c803e03300c100c0c3000303c1
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 814696477
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3070ccf0040c1003300c00c303030c00cc
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0fd00c803e3f07fc1f3043c1cf040fd
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 942696477
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fd00c803e03300c100c0c3000303c1
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 1070696477
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 1134696477
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 574696477
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103303cc0304ff000c0c3033c000c
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e0ff40320cc80fe
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 638696477
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf00cfc03ff00ccc03f30000c030300f0c030f0
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40fc1003f40cfd03f3000c1003300ccc00f3003c1
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8033e03cf800fe03cc8003e000c80c3200cc80c3e
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c030303ff800030300c0f03
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1214696477
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00c8fcc03043c10330ccc00c0c3000303cc
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f3c3f83fe00fb03e03fb3fe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1278696477
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f803200f83fe0f043cc030400c00c0c3003300fd
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 78704477
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 142704477
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040010304ccc00c0c300033ccc
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f2c3f40320fc8ff2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 206704477
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 270704477
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff2c03b3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 398704477
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307ccc03070c1003300c00c303030c0ccc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f203f70fd00cb3f2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 462704477
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304ccc00c0c300033ccc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f2c3f40320fc8ff2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 526704477
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff2c03b3f200cb0320fc8ff2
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
noncomputable def c352M : Machine 4 := unpackMachine4 718704477
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 782704477
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307ccc30040c1003300c00c303030c0ccc
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00e00c83f2f3040fdc3f73f2
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 910704477
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cfff20fcb3f23fcb00e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1038704477
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13333ccc030400c03300f000c0c30c3c30cc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380333fcbff200380320fc80fd3f07fc1c3f73f2
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1102704477
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1166704477
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fd3030ccc00c0c300033ccc
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 94704477
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307ccc03070c1003300c00c303030c0ccc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f203f70fd00c8ff2
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 158704477
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0040c1c304ccc00c0c300033ccc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300cff200c83f2cfcbff2
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 222704477
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300cff2c0c83f2cfcbff2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 286704477
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300fff20fcb3f23fcb00e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 414704477
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0320fcb00e33300c100c0c3000300fd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 478704477
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1000f40c010c330f0cc00304000c0c0333030000c0303000cc0030c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00300c0c00ce3003bc00e0c00c00f200fc80032003f4c0fd300c833f2
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 542704477
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc030fc800ec0380c103f400c00c0c303330032
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 734704477
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3040fd0030ccc3f33cf03fc3c3000c0c3033c3ff0
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c330fcb00e0ff4ffd00cb0ce
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 798704477
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13307cccf0040c1003300c00c303030c0ccc
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfff2c038c330fcb3f203f70fd00c8ff2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 926704477
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0320fcb00e33300c100c0c3000300fd
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1054704477
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0380330fc80fd00c800e03040cc33300f000c0c3000303c1
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 1118704477
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0320fcb00e33300c100c0c3000300fd
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 110704477
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307ccc03070c1003300c00c303030c0ccc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f203f70fd00cb3f2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 174704477
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010304ccc00c0c300033ccc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3f40320fc8ff2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 238704477
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f200cb0320fc8ff2
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 302704477
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c300033ccc
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fff20fcb3f23fcb03e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 430704477
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ccc030700c00c0c300030ccc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3f40320fc8ff2
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 494704477
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03070c100f7c0c333000c00c0c303033ccc
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03cfc8ff2ffc8cf2f3c80f200cb032c3c83f2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 558704477
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff200c83f2cfcbff2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 814704477
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cccf0040c1003300c00c303030c0ccc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffcb03e00c83f2f3040fdc3f73f2
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 942704477
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c300033ccc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30ccff200c83f2cfcbff2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1070704477
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13333ccc03040cc00c0c3000330cc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ffc803ec0fb3f2c3f40320fc8ff2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1134704477
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff2c0fb3f200c83f23fc80fd03070c1333003030c000cf3330fd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 126704477
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c30700c00c0c300030ccc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330cff200c83f2cfcbff2
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 190704477
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30703df030ccc00c0c300033ccc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fff2c0f8cc30fcb3f2c0c8cf2f3c8ff2
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 254704477
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c0320fcb03e33300c100c0c3000300fd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 446704477
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1fc30cccf33030ccc3000c00c0c303030f0c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33fcbff2c0fb0f20fcb032c3f403203cb3f2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 510704477
noncomputable def c385tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1e3b963c0072ee915276c00d63cc2700048b044400d63c0072ee58f169c00122c72700048b121c0003000000000c0081c000300004000203249c00122c
noncomputable def c385tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb6d7f2e21169eed7a8c1ed7f2e210db5fcb884a6d7f2e2129b63ab884b6d8eae2138dcbbb07c00d2ee71900363b9c64e378eec1f37a5fcb884
noncomputable def c385tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 507225172) c385tlll c385tllr
noncomputable def c385tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7272eed5b649cbbb56d0008ee54d4010bb99455a72eed5b442000cf1d9d20033c778deed7a8c927bb5ea3309eed7a8c00000310040023b8f1d
noncomputable def c385tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb8f1c08002e54702b787f287744200007029d20001c0a9e23aa1ddb788ea8774791fca19d1d67f28674d71fca19ddf07f286769e1fca1dd
noncomputable def c385tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 208787977581) c385tlrl c385tlrr
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122925447820) c385tll c385tlr
noncomputable def c385trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x1d6bb58e78d72ed639e007ca1b568037286d72007ca1b649c9c33db4a9270cf6d2801033d1226d60002c38002e64d125a70cf6d2b09c33db4a
noncomputable def c385trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xe37ca1a70a9e2e7f7ca35cd639ee879358e7badf0d639ee879002e7badf000b9ee875802e7badf0bb58e7ade358f7aa35c00b9ee875b58e7ba
noncomputable def c385trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 32529802142) c385trll c385trlr
noncomputable def c385trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x1edca1b788db7286de2a6daa1b78adb6a86de2de9ca1b78b7a6a86de21edaa1b78a7ea3b9fd69fa2ee7f5b7e8bb9fd6dfa8ee7f58db6a86de2
noncomputable def c385trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xc27b9fcbaf8dee7f2eb5a7b9fcbadc9ee7f2eb927b9fcbac03758ee73007d63ba4e76c02ee5bb6dca1b78844402ee5b007d63b96f8df58eac3
noncomputable def c385trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 179166539234) c385trrl c385trrr
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 197080381386) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74490841870) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0xbb57f28ee2ee8ead63b9f00b003000), (unpackWindows 24 2 6 0xb78a78e37df0b6da6d36d1edde9c279277275a71e435c9db1d69d211100d108007004000), c385t⟩
theorem c385tlll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlll.values = true := by
  decide +kernel
theorem c385tllr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tllr.values = true := by
  decide +kernel
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 507225172) c385tlll c385tllr (by decide +kernel) c385tlll_closed c385tllr_closed
theorem c385tlrl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlrl.values = true := by
  decide +kernel
theorem c385tlrr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlrr.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 208787977581) c385tlrl c385tlrr (by decide +kernel) c385tlrl_closed c385tlrr_closed
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122925447820) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trll.values = true := by
  decide +kernel
theorem c385trlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trlr.values = true := by
  decide +kernel
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 32529802142) c385trll c385trlr (by decide +kernel) c385trll_closed c385trlr_closed
theorem c385trrl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trrl.values = true := by
  decide +kernel
theorem c385trrr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trrr.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 179166539234) c385trrl c385trrr (by decide +kernel) c385trrl_closed c385trrr_closed
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 197080381386) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74490841870) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 574704477
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3200cc800fd0cf3000c100ff4000c0c33030f0000c030300f3c03ccc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30c33c3333f830c30330c0f3e33cf8033e03fc8c03e30cf8c0fe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 766704477
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c307c0c00c0c300030ccc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ffcb03e33cf3f200cb0320fc8ff2
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1086704477
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c103f43cc3f300c100300cc00c0c300fc0ccc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf3fe03cccf303fb0fe0fc803ec0f83fe
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1150704477
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cff8cf3c0f80320fcb0fe03f4fcc030400c00c0c3033303fd
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1214704477
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff803203040fd333003030c000c3f303f2
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 69112477
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 72312477
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd00c800e033000100c0c3000300c1
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 75512477
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 78712477
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c032003800303300c100c0c3000300fd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 85112477
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 88312477
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd00c800e033000100c0c3000300c1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 91512477
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200380cc00c0c3000300c1
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 94712477
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c032003800303300c100c0c3000300fd
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 101112477
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200f80cc00c0c3000300c1
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 104312477
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103330cc300400c00c303030c300c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c03233040fdc3f403e
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 110712477
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc030400c00c303030c300c
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c03e03f70fd00c8c03
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 117112477
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c3c103f403200300cc00c0c3003c00c1
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 120312477
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f403200f80cc00c0c3000300c1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 123512477
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3300c1c304c0c00c0c3000300cc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0f200cb03203c803e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 126712477
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c03200f80c303300c100c0c3000300fd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 197112477
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03203380c100c0c3000300fd
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 200312477
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300c800e03380c100f400c00c0c3000040fd
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 203512477
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c800e03380c100c0c3000300fd
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 213112477
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c13304ccc0c3330c3c30fcc
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320ff73fd00c8332
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cf383c3cf0f0cec03b30e03383ce
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 216312477
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c300c83c103f400e0c040cc00040f000c0c3000300c1
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 222712477
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403230300c100c0c3000330c1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c0c3c3cf0c303c3c80cec33b303
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 229112477
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c303f8032c0cb0fe03f40c1c30400c00c0c3030330fd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 245112477
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe00c83c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 248312477
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c0fd00c803e03300c100c0c3000303c1
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 251512477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3040fdc3f4cccf33000c00c0c30f0300c1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c3f83c3cf0fff2c0fb3f2f3c83f23fc80fe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1537912477
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0320f0c0c100c0c3000300fd
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 2817912477
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00c80c30f0c0c100f400c00c0c3000040fd
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 7937912477
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd003040cc10cc33300c00c33330c000303330cccc33030000c0303000cc0300c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfccf0c03c30cf0c00cf033c800f2303c80032033f4ccfd300c8ccf2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14337912477
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0c032c0cb3c303f40c1c30400c00c0c3030330fd
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 15617912477
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f40320f0c0c100c0c300030c3d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 389112477
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc030cf00fc0ff0ccc0f3000c0c300cc00f0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04fcc03070c10330ccc0c3330c3c303cc
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cff403203f70fd0ff7032
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3cecf383c3cc380ce003b00e0c3b0ce
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 392312477
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0c0c3000c0fc0ff0c030f3003c033000c0c30ccc0cf0
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c13304fcc0004ccc3c300cc0f30301
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3fd00cb0fd0cf40fd0ff7032
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3030f0c30f0f0ce0f3b30ec03830e033b3ce
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 395512477
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0003300cccc0f3000c0c300cc0cf0
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304cc103f4fcccc30f0c33300c1
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332cff4032c0c80f2
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cf383c3cf0f0ce0c3b30e03383ce
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 398712477
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf300fcc00f30000c0c0300c0c30f30
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400c1c030430cc03c330f0c33c303ccc
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc80cfdc33f400fdc3304ccc10f30700fd
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0c03c3c0f0ccf0e00fcb03f23003b0003
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 405112477
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304ccc0c3330c3c30fcc
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032c3f43fdcff7032
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0cecfcb00ecc3b3ce
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 408312477
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c004fcc0004c010f330cc3330f0c0c3330c03333cc
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83fdcff703203f73c13f04cc103070c10f070fd
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3cf3b0ce0f383c3cc3b00e0c3b3f2c3c83f200380ce
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 414712477
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c13304ccc0c3330c3c30fcc
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320ff73fd00c8332
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c0c3c3cf0f3cec03b30ec338c03
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 421112477
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304ccc0c3330c3c30fcc
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032c3f43fdcff7032
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fecfcb03eccfb3fe
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 424312477
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c330f0ccfcc0000c300330f3033cc03030000c0c03003cc03f30
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330400c1c030430c10f33030013033030cc333333001
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfd000cb00fd033f70cfd0cf0733c1333043cc1cf30400fd
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c03c3c0f0cc3c3300fb0f3e00fcb03f2c00f8cf3e
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 430712477
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300303f30000330f30000c0303003cc0cf30
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330700c1033043cccc3c30cf0c0c33000c1
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c430tll c430tlr
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0f03c330f0f3003300f8cf3e00f0c03f2000cb0032033f43cc1003f700fdc33f703f2
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 437112477
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304ccc0c3330c3c30fcc
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032c3f43fdcff7032
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0fecfcb03eccfb3fe
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 440312477
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c003300c3030f3033c033000c0c30ccc0ff0
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10f333cc03330cc3330fcc
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cff403203f70fd0ff7032
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c3ccf80fe00fb03e0cfb0fe
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 443512477
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc8040005dd12012236000e57374d8eeea3400083bb911374d800395ca6da00030b00000eee89046da00030b1b8380001800000000060088380001800008000103088d8eeea34
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11b68077763a6da01ddd8f74d800b6caa6e801df6e888d800b6ca000801ddc8e9b9000058e011001df6eb6dc0000382db70000ee74044000038246e400016391ba0077dba
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18253626269) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb80018000), (unpackWindows 10 3 5 0x374d911bdb714dd11ba536d46da02200020000), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18253626269) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 446712477
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c0c300cc0f30
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c13304ccc0c3330c3c30fcc
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320ff73fd00c8332
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fec0fb33ec3f8cc3
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 453112477
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f380320f040fd003830103303cc0fc003030c00f000300c1
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 456312477
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc00043010fc000c00c0c3003c00cc
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303383ce030c03200f40fd0ff400e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 459512477
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f380320f040fd003830103303cc0fc003030c00f000300c1
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 469112477
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0c003300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1cf30ccc0f300cccc30f0cc330fcc
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f20cc8032c0cb3320ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c30f380cec33830e003b00ecc3b3ce
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 472312477
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f3803203043c103f400e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 475512477
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0400c03303cc33c03f000c0c3003c0ff0
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300380ce0f380320f040fd0ff4332
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 478712477
noncomputable def c441tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c441tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c441tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c441tlll c441tllr
noncomputable def c441tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c441tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c441tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c441tlrl c441tlrr
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c441tll c441tlr
noncomputable def c441trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40fdc0f433dccf70fd
noncomputable def c441trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b3f2003b0f20ccb33203c83f2
noncomputable def c441trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c441trll c441trlr
noncomputable def c441trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3cecc380cec33b3ce
noncomputable def c441trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cc0cf03030ccc3
noncomputable def c441trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c441trrl c441trrr
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tlll_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlll.values = true := by
  decide +kernel
theorem c441tllr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tllr.values = true := by
  decide +kernel
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c441tlll c441tllr (by decide +kernel) c441tlll_closed c441tllr_closed
theorem c441tlrl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlrl.values = true := by
  decide +kernel
theorem c441tlrr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlrr.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c441tlrl c441tlrr (by decide +kernel) c441tlrl_closed c441tlrr_closed
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trll_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trll.values = true := by
  decide +kernel
theorem c441trlr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trlr.values = true := by
  decide +kernel
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c441trll c441trlr (by decide +kernel) c441trll_closed c441trlr_closed
theorem c441trrl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trrl.values = true := by
  decide +kernel
theorem c441trrr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trrr.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c441trrl c441trrr (by decide +kernel) c441trrl_closed c441trrr_closed
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 485112477
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c13c040c10f04fcc0c043ccc330ccccf33301
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3fd00cb0fdccf40fd0ff7032
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 501112477
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff80320f040fd00f830103303cc0fc003030c00f000300c1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 504312477
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff80320f040fd00f830103303cc0fc003030c00f000300c1
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 510712477
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040cc0f303f000c0c3003c000c
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c03e0f040fd00c80fe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 709112477
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c03b0fd00c83f3c307ccc030400c00c0c3033300fd
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 712312477
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf00ec3f40320fcf0c100040c1333003030c000cf3300fd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 715512477
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c03b0fd00c83f3c307ccc030400c00c0c3033300fd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 718712477
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc03300cb00e0fcc0fd03070c1333003030c000cf3330fd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 725112477
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f4032c038ccc00c0c3000300c1
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 728312477
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ccc3007c01003300c00c303030c0ccc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3f40323307cc103f700e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c452M : Machine 4 := unpackMachine4 741112477
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c0fb0fd00c83f3c307ccc030400c00c0c3033300fd
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 744312477
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307ccc30040c1003300c00c303030c0ccc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc032f3040fdc3f703e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 757112477
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3fb3fe00c80fd0ff703e3f3000c3330cf000c0c303fc00c1
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 760312477
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3300c1c30700c00c0c300030ccc
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03e03f70fd00c83f3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 763512477
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c307c0c00c0c300030ccc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcf200cb03233cb03e
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 766712477
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300c1c307c0c00c0c300030ccc
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300cb032c0fbcf3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 5889912477
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc304cc103f700c3004c3000c303000300c1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff300c80330fcc00f
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18689912477
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f7cc1c304cc103f700cf004c3000c303000300c1
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f300cbc33cfcfc3f
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 837112477
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33803233383f303f40c1c30400c00c0c30c0330fd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 840312477
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000300c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 843512477
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f3c3f70c103f400c00c0c300304032
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 853112477
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03070c1303030c00c0c30003330c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3383f3cfcf0f200cb03203c8cce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 869112477
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfec0c8cfe0fcf0fdc3040fdf03003030c000c0304032
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 885112477
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f303f000c0c3003c000c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff80fe03f403200f8cfe
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 891512477
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb03233cb0fdc3040fd00cbfccf330fccf03003030c000c33300c1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33fbff2cfc8ff2c0f83fe
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 2177912477
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcc0320fccff303f40c1c30400c00c0c30c0330fd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 3457912477
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000300c1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 8577912477
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4f0c03070c1303030c00c0c30003330c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfcfccff3333f0f200cb03203c83f3
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14977912477
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3c0c83f33fcf0fdc3040fdf03003030c000c0304032
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 16257912477
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03f40320fcc0c100c0c300033c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1029112477
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f300380fd00c80ce03040cc0f303f000c0c3000303c1
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1032312477
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30001030400c00c0c300fc00cc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e03f43fd00c80ce
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1035512477
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f300380fd00c80ce03040cc0f303f000c0c3000303c1
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1045112477
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300c0fc33f03fc33303cc0c3000c30300cc0cf0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83fdcff40fdcf04fc1c3f4032
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff30f3b3ce0fcf30e033b00ecfc800e0c3b0ce
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1048312477
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3803203043c103f400e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1051512477
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f303f000c0c3033c0ff0
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3833203f43fd00c800e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1054712477
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04fcc03043ccc330ccccf330c1
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ecc3800e0fcb3f2c03b33203cb032cff40320ccb0f2
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3ccccf330fcf03330cf3cec3383ce00cc333
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1061112477
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073cc33303cc3f300cc0030c0ccfc003030c03f03fc30cc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803e00cb0320ff4fc103f70fdcff703e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1077112477
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe00c83c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1080312477
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f300f80fd00c80fe03040cc0f303f000c0c3000303c1
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1083512477
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3033cc0c330f0ccfc330000c3c0333030000c0303003fc3f00c
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32f00c80fc1003f7c0fd3ff33ffccfcf300fcc0ff3000c1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fbc03e0ffc8fff2fffc8f3f2fcfc803f23c3cbf0f20cfc80ff2
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcccffef3ff803f330ffbc3fe303fbc0fe00ff80ffe
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1086712477
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f300f80fd00c80fe03040cc0f303f000c0c3000303c1
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1093112477
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc00e03f403203383cc030400c00c0c3003303c1
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1096312477
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103040cc00c0c3000303cc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e03f43fd00c80ce
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1099512477
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc00e03f403203383cc030400c00c0c3003303c1
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1109112477
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030c3fc000cc0333303cc0c3000c30300cc0cf0
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04fcc03070c133303cc3c300ccc3333cc
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f20ccb33203cb3fd00cb0fd3f040fd0ff7032
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3cecf383f3cc380ce003b00e0c3b0ce
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1112312477
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c0c3003c000c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3803203043c103f400e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1115512477
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f30ff000c0c3033c000c
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce0f3833203f43fd00c800e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1118712477
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fdcf04fc103f70c13304fcc0f333cc03043c1
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30ecfc800ec0380f2c3c833200cb032ccc83f2
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3ccccf330fcf03330cf3cec3383ce00cc333
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1125112477
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c133300ccc33000c00c0c3030303cc
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200fb3fdc3f43fd00c80fe
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1141112477
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe00c83c103f403e0f3000c03300f000c0c300fc00c1
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1144312477
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc03e03f403203f83cc030400c00c0c3003303c1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1150712477
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f803200f83fe0f043cc030400c00c0c3003300fd
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1157112477
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80fdc3f40c13f33fccc3043cc3333ccc033003030c000cc3333cc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3c33b00e033bff2cfc8ff200383ce
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1160312477
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc83fdcff40fdc30403dc3f40013f33fcc333003030c000cf3300c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cffce03cc3f3cf3b0ce0f3bff2cfc8ff2c038fce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1163512477
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f2c3f70c103f4032ff33ccc3f3000c00c0c3033300c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33f3bfcecfcf0ce0f3b00effc800e033b3ce
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1173112477
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce00fcc0ff2033f400323033833cc003043330000c030300003000fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1176312477
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf33000c30333c0cc303c3c0f0000c300300c0c0000c
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30307f3010030700c10cc073301fcf30c001f0004f301
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff2f3fc8003203fcb0ff2fcf0400fd0cf0733c13cf0700fd
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3c0038c0cecffc8fff2fffcbc0ce
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1182712477
noncomputable def c500tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c500tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ccffc0000ccc03333f00f3c33cf00cfc03ff0
noncomputable def c500tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c500tlll c500tllr
noncomputable def c500tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcccf33033ccccf333f0c0cc33330c0fc3330cc
noncomputable def c500tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40cfd0030400fd303f4ccfd
noncomputable def c500tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c500tlrl c500tlrr
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c500tll c500tlr
noncomputable def c500trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8cf32303c80cf200cc8c332300c80c32330c80f32
noncomputable def c500trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce33c3800ce30338cc0e03fc8cff230038c30e
noncomputable def c500trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c500trll c500trlr
noncomputable def c500trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330f0cf3c3300ccc303330f380fce33f3b3033
noncomputable def c500trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcc03f303ccc3f33cfccc33f3
noncomputable def c500trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c500trrl c500trrr
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c500t⟩
theorem c500tlll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlll.values = true := by
  decide +kernel
theorem c500tllr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tllr.values = true := by
  decide +kernel
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c500tlll c500tllr (by decide +kernel) c500tlll_closed c500tllr_closed
theorem c500tlrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrl.values = true := by
  decide +kernel
theorem c500tlrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlrr.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c500tlrl c500tlrr (by decide +kernel) c500tlrl_closed c500tlrr_closed
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trll.values = true := by
  decide +kernel
theorem c500trlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trlr.values = true := by
  decide +kernel
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c500trll c500trlr (by decide +kernel) c500trll_closed c500trlr_closed
theorem c500trrl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrl.values = true := by
  decide +kernel
theorem c500trrr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trrr.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c500trrl c500trrr (by decide +kernel) c500trrl_closed c500trrr_closed
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1189112477
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03203f40c1c3070fd3f30cccf33000c00c0c303033fcc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcf0fe0ffbff2cfc8ff2c0fb3fe
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1205112477
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff83f20ff4032c0f80c13330fcc3fc003030c0cf000300fd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1208312477
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccf033033ccccf33000c000c0303000030c0cc
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07c0c10030700c13030433c1
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcbcff20ffcb0ff2c03f4003203fc8cff2
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcfc0fefffcb003e303f803f3
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 1211512477
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf200cb03203f40c1c3070fd3f30cccf33000c00c0c30f033fcc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ffb03ec3f8ff20fcb3f2ffcb3fe
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 1214712477
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff803203040fd333003030c000c3f303f2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 453568477
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 456768477
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe300c3c100f4032033000100c00f000300c1
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 459968477
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 463168477
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300f40320038001030400c00c00f003303c1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 469568477
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 472768477
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe300c3c100f4032033000100c00f000300c1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 475968477
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c800e03300c100c00f000303c1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 479168477
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300f40320038001030400c00c00f003303c1
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 485568477
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc33f03fc30f000c0c3003c0cf0
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304fcc03043cc03330cc33333cc
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcf04fc100f40fd
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0c803ec0fb0fe
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 488768477
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3073cc30070ccc0300cc0f30ff00fc33f0c3c0030c0c00f033c000c
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fe0ff8032cff4ffd00f8cfdc0f4c3d3f04cc10f073c100f43fd
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 491968477
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3230f403200f80c10f0400c00c00f0033003d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 495168477
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 501568477
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 504768477
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 511168477
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1730384477
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f30700c00c303000300c1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf200c80f2c3cbcf2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 3010384477
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f33c80f2c3cbcf2c0f70c100f700100c000c0304032
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 4290384477
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f33c80f2c3cbcf200c803dc0f40c100c000cc307032
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 5570384477
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c030c0100c30300033c01
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f003300cc0fc3c8cf2c0f403203cbcf2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 15810384477
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330700c00c30300033c01
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8c0330ff0f2c0f403203c8cf2
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 453592477
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 456792477
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0403d00380010c0400c00c00f003300c1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 459992477
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 463192477
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c3003803d00c800303040010c0400c00c00f003303c1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 469592477
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 472792477
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0403d00380010c0400c00c00f003300c1
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 475992477
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f40320038301030400c00c00f003303c1
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 479192477
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c3003803d00c800303040010c0400c00c00f003303c1
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 485592477
noncomputable def c534tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d5656ec1ca8d595bb0001d3656ec1ca8cd95bb08aa33656ec00070113bb072a2044eec1ca88000ba000000000600002000050c8aa20002e822a88113bb0
noncomputable def c534tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aa20001570007011355c72a35bd6ec22a8d6f5bb072a20001571ca8cef5bb08aa33bd6ec22a882f5bb0001c0bd6ec1ca882f5bb0001d3bd6ec000756f5bb0
noncomputable def c534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381783325616) c534tlll c534tllr
noncomputable def c534tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d3bd5571ca8cef555c001c0bd5571ca882f555c8aa20bd5570007559555c72a35655571ca8cd9555c8aa2044d5700074d9555c8aa336555722a8d59555c
noncomputable def c534tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaddce40005eb77390000cab1ce40005eac739000089ddce4000226c711011400226762a8d6f555c001d5bd5571ca8d6f555c0000000c805515000899d
noncomputable def c534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381776377180) c534tlrl c534tlrr
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969377850716) c534tll c534tlr
noncomputable def c534trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5454cadeb140e55eb7ac5039489deb155152277ac50394cadeb155155eacac50394005eb1551532acac5545489b2b140e532acac503957ab2b155150017ac5
noncomputable def c534trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x394005e35951500178d65454cab23580e55eac8d654557ab23580e5226c8d6545489b23580e500088ce01140000e095150000382545400223380e532ac8d6
noncomputable def c534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448845474501) c534trll c534trlr
noncomputable def c534trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d36558adca8cd9562b0008044d8adca8811362b8aa2044d8ad5155eb78d6228e000100d51532b78d6545489de3580e532b78d603957ade35a2a38000403
noncomputable def c534trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72a35bd58ae2a8d6f562b72a33bd58ae2a8cef562b001d5bd58adca882f562b8aa20bd58ae2a8d59562b001d56558adca8d59562b001c0bd58ac0074ef562b
noncomputable def c534trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381774935595) c534trrl c534trrr
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61507860694) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61507816133) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17add95ba277002f5bd677a82f5ab2b3654089deac655889b00040000), (unpackWindows 8 3 5 0x8aa2e5440072a2a039402280020000), c534t⟩
theorem c534tlll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlll.values = true := by
  decide +kernel
theorem c534tllr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tllr.values = true := by
  decide +kernel
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381783325616) c534tlll c534tllr (by decide +kernel) c534tlll_closed c534tllr_closed
theorem c534tlrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrl.values = true := by
  decide +kernel
theorem c534tlrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrr.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381776377180) c534tlrl c534tlrr (by decide +kernel) c534tlrl_closed c534tlrr_closed
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969377850716) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trll.values = true := by
  decide +kernel
theorem c534trlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trlr.values = true := by
  decide +kernel
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448845474501) c534trll c534trlr (by decide +kernel) c534trll_closed c534trlr_closed
theorem c534trrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrl.values = true := by
  decide +kernel
theorem c534trrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrr.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381774935595) c534trrl c534trrr (by decide +kernel) c534trrl_closed c534trrr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61507860694) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61507816133) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 488792477
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x304c3010cc040301303303001c0c0400cc00030c00cc03c00030300c000f0303c300cc
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c30030f00c3c00fb0032000f83003c00f433c1000f703c10c30403c130f040032
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 495192477
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 501592477
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 504792477
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 511192477
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 549496477
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 549568477
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 549576477
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fd00c803e03300c100c0c3000303c1
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 565440477
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0403200f80cc00c00f000300c1
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 3131840477
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300cc0f00f8cf2f3cb03e03cb0c100cb00100c000c03070f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15931840477
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330700c00c30300033c01
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0f8c0330ffcf203cb0f233c803e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14658288477
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0c00c003f000c800cd0c33400f200304000c00c30f030000c0303000cc00cc1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 14658384477
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040fdc3f7c0c00c0c3000300c1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fc8c03
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 21064640477
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc3c100c800e033000100c00f000300c1
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 21096640477
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00400c10033300cc30330c0f00003000f0000c0c030c03c0c00c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003f000fb003e0c00c33c1000cb03c10c30403c130f070032
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 21099840477
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0330c803ef00c0c10f0400c00c00f00330032
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 757464477
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100300cc0f30cf000c3c3003c03f0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fe0ff803e33343cd00cb03e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1986288477
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03c8c3333370c13304032cc3300c0c33c3000c303000300c1
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 3266288477
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c032c304ccd03cb30cc00400c00c3c300c300c1
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4546288477
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303f032333403203cb30c030400c00c3c300c330c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 5826288477
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c00c303330cccc0000c00cc30330000c330303c0c0c330
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334ccc10f3073cc1c03040cc130c33330c003070cc1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c800f2c03c8c0f2333340032cc3340ccdc3334c032
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330fcc0ccc0f3333c8c0330c0ccccf3
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 8386288477
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c330c300c100c3c300030ccd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 9666288477
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303cccd00c80f20c300c100c3c30003000d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 12226288477
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c30330003c00f20c3340032000cc0cc100c3000c100cc000300c0c0f0300003000cd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 14786288477
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c8c330c300c100c3c300030ccd
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 16066288477
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00730c3c33f0c003300c00c3030f0c030c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2c3c8c333337ccdc304cc1f304032
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17346288477
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c33f0c030430c00c3c30003330c
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f2f334032f0cb0f2
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 18626288477
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f0cfc3030c00c3c30003330c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f23337ccd00cb0f2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 22466288477
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc00320033430cd003c8030c003040330000c0f030000300cc1
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1986296477
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc01003040c0100c33030cc3007033000030f030000c0c03000cc0c00c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f000cb0032003c8030dc0c370cc10c3040cc13330430cd
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 3266296477
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0133004c00100c33030c03007033000030f030000c3003000cc3000c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f0c3340032003c8ccc100c340cc1c0304c0c1c3307030d
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4546296477
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03073c0100304cc01030070c010f007030c00030030cc0cc000303c0c0033030cc0c30c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c3033cc0cc00f2000c8c032c03c830cdc0c34c30dcf3070cc1333043cc100c3730cd
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 8386296477
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc300f000c8030d0c33400f200304030c030040330000c0f030000300cc1
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 9666296477
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c00f20c0cc30cd00034030d000c800c1000040c010003000303c0c0033000c300cc1
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 14786296477
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc303f000c8030d0c33400f200304030c030040330000c0f030000300cc1
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 16066296477
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c01f3004f00100c33030c03007033000030f030000c3c03000cc3c00c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0ff00320c3340032003cbccc100c340cc1c0304f0c1c3307030d
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18626296477
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11c01ea782b77007a9e024203d715321080f5c54cbc203d7153155b800050c012001e9532ad4800018000000000601474800018000080001432b78007a54c
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x155b8f587290121ae61ca6ea38003d25555a000f4940020f58729011401eb076b75007ac1d841c3d72782f070f5c9e00000000c8048a38003d25
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620370446816) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xade1ae4e0e49050f5cc552421ae4e0e61086b93839bc21ae4e0e40020f53839556e3d4e0e6b786b987298421ae61ca6f086b9872982aa01eb8d40486b93839
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20aa800068f82aa000efac8a38000483ba8e000120d55680004832414000ebaaf050003aeabc143d731540450000382add40000e0a105007aaf2
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269101018197) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620735596329) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1eb801e80018000), (unpackWindows 17 3 5 0x2ab782ab5bc2f08421024200241556d6eabc150828905008aba8e451c0020000), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620370446816) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269101018197) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620735596329) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 709504477
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38c33333403200380cc03040f000c3c3000303c1
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 712704477
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320c380c100c3c300030ccd
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 719104477
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cc30e00cb032cc380c1c30400c00c3c303030ccd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 725504477
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5562db49aa15588ed26a8001cdb49aa1558800050c000000006014748000180000800014300020ed26a8
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16935ce48a38003b258a8e000ec94000000320155623b494d000736d25345562db494d00005a4d711
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894589748) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39526dab280e50076acaac5401dab28045007691e8aab6936d140450000382ac540000e0ab15007691e
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aab693636e2aa80038db72ab693636e2a38000483039526da55ab1549b6956228e000120dcaa80038db
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960651938506) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970008283973) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d803b36d21da569340018000), (unpackWindows 11 3 5 0x11555caaaab1001d58a80e5008a8a8e451c0020000), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894589748) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960651938506) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970008283973) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 731904477
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000c00304f3f0000c0f0303c3c0fff0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc30330cccc030e0ff340032030c80f0e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 741504477
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff00030c0c33c3cf000c0c30f0c0ff0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd03070c1f330fccff300cd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8f32fccb03ec0c83323f37fcd00cb332
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 744704477
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8c3333340320cf80c1c30400c00c3c30c030cc1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 751104477
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0c00c3c3000300c1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3ec0c833eccfbf3e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 757504477
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf83033000c803c10c334003e03330000c0033000f0000c0f030033c000c1
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 3266312477
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03230cc0c100c3c300030ccd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 4546312477
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc33c0c80f2303f0c1333400c00c3c300304032
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 5826312477
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3300cb03203cc0c1c30400c00c3c303030ccd
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c584M : Machine 4 := unpackMachine4 8386312477
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55e2da49aa15788e926a8001cda49aa1578800050c000000006014748000180000800014300020e926a8
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14935ce48a38003a258a8e000e894000000320155e23a494d0007369253455e2da494d0000524d711
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894327604) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x228e000120c0e549b4bcabc5526d2f280e50074bca8aaf49369140450000382bc540000e0af150074bca
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbc5526d257e2abd24d8d3039526d257e2ab80038d3011401d247ef15007491f72ae000e34dcabd24d8d3
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351407235) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970268330565) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d003a36921d2549340018000), (unpackWindows 11 3 5 0x1155dcabaaf1001d78a80e5008a8a8e451c0020000), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894327604) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351407235) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970268330565) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 9666312477
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc100030030c0300430f00cfc0f030000c0303000cc03ff0
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c030f0c0cc033303ccc0032003c803cd0033430cd03f340033
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 10946312477
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000c00304f3f0000c0f0303c3c0fff0
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f3300c3c30330ff340032030c83333
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 16066312477
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f333403230cc0c1c30400c00c3c30c030cc1
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 17346312477
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c8c33f0ffc32f3340320304030f0c000c3334cf2
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 18626312477
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0c00c3c3000300c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcf3c0c8c3333cc33f
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 22466312477
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030c003040cc10cfc03ff0000c0f0300c3c0000c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00ccc0f330c0fc00f200f340fcd000c83033
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 757544477
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f040cc33303cc33c03f000c3c3003c000c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfe0ff8ffec0fbc3e0ff403200f80fe
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 709568477
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f403203383cc00c3c3000300c1
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 712768477
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300380ce33f43c100f403200040cc0f300f000c3c3000300c1
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 715968477
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f300c100c3c300030cfd
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 728768477
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300380ce33f40c10f0403200040cc0f300f000c3c300030301
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 731968477
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4fccff300c1f0303cc00c3c3000333cc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c33ccc8f3200cb0320ccbf32
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 735168477
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30400c03303cc33c03f000c0c30f0c0ff0
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3ce00ccc3300c800e03f4cfd0ff40ce
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 741568477
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe30cc032c304cfdc0c83cccf3000c00c3c3030300c1
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 744768477
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c00c3030f0c300c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c803e03f8c3d03070c13304cfd
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 747968477
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13f33fcc03043cc00c3c3000333cc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3ef3f4032f0c80fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 757568477
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303f83fe00c83c133f403e0f3000c03300f000c3c300fc00c1
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 760768477
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3333f403200f83cc030400c00c3c3003303c1
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 767168477
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c133f7fcccf30fcc0304cccf33000c00c3c30f0303cc
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcf0fe30cf03e00cb03203f8cf3
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 709576477
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce0f043cc030400c00c3c300330cfd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 712776477
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103040cc00c3c3000303cc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203f4cfd0ff400e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 715976477
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce0f043cc030400c00c3c300330cfd
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 728776477
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103303cc00043f000c3c3003c000c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f380320f04cfd0ff400e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 731976477
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33ccc0f333ccf0300cc00c3c3000330cc
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd3f07fc1c3043c1cf04cfd
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038f32fcc800ef0c833200cb03230cb332
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 735176477
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040cc0f300c133c0ff000c0c30f0c000c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3803330cc00e33f43fd00c80ce
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 741576477
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13f303cccf300c1c330c0c0333c3000c0c300030ccc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83fec0cb3fd00c8cfd03f70fd0ff403e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 744776477
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33043c103073cc30070c1c33300c0333c3000c303000303cc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e3ff403203f8cfd0ff40fd3f04c3dc3f73fd
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 747976477
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00c83fd33f7cfd3ff43cc030400c00c3c3003303c1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef0c803ef0fbcfe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 757576477
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fe0ff803233f43fd00f80c103303cc0fc0030f0c00f000303c1
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 760776477
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f83fd00c80fe0f043cc030400c00c3c300330cfd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 767176477
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333ccc3033c0c00c3c3000300cc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4fc1ff04cfdc3043c13f33fcc03073c1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fe00cb032cff4ffdfff403e
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 709584477
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200383ce03300c100c3c300030cfd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 715984477
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce0304cfd00c3c300030032
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 728784477
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c3c3003c000c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203043c133f400e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 731984477
noncomputable def c619tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcee9cbd0cbf34beef432fceefbbd0cbf3cbeef40002000050c000000006014748000180cbf200006032fc807bbd0
noncomputable def c619tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cdf7796ccbf3ca5e5b007c8f7796ccbf23dde5b32fcee9796c23f2000e5b32fc800396c01f3ba5e5b007cf29796c
noncomputable def c619tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873969104) c619tllll c619tlllr
noncomputable def c619tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cd394bf001f37dd2fc32fcdf74bf004737dd2fc32fc8f74bf001f34e5e5b32fcd39796c01f23dd2fc011c8f74bf0
noncomputable def c619tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e5fba5f794003ee97de53e5fba5f794f978003de504734e52fc00000003201228e000f695f978003de5
noncomputable def c619tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503841430512) c619tllrl c619tllrr
noncomputable def c619tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503853893996) c619tlll c619tllr
noncomputable def c619tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97d397de57e5e3ddf794f97df77de57e5f7ddf794008f297de5000fca5f794f97f297de57e5fca5f794f978f77de5
noncomputable def c619tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x729ca1e011401ee87800052fba1e0001ba72879f99000060e01140000e080005f7438200014e50e080005394892
noncomputable def c619tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171059404261) c619tlrll c619tlrlr
noncomputable def c619tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fceefba3ecbf34bee8f807ceefba3e23f3bbee8f807cd2fba3e01f201ee8f88fc807ba3ecbf201ee8f88fcd2fba3e
noncomputable def c619tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f3ca728fb2fcee9ca3e0009ca728f807cee9ca3e23f3cbee8fb2fcf2fba3e0009ba728f88fcee9ca3e
noncomputable def c619tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33540782654) c619tlrrl c619tlrrr
noncomputable def c619tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553076650) c619tlrl c619tlrr
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2397666789) c619tll c619tlr
noncomputable def c619trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8fcf28c7ca23f3ba31f2b2fcee8c7ca01f3ca31f2b2fc800c7cacbf3ca728f800052fba4623f20031f2807cee8c7ca
noncomputable def c619trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcd38c7cacbf37db1f2807cd38c7ca23f34e31f2807cdf6c7ca01f23db1f288fc8f6c7cacbf23db1f288fcdf6c7ca
noncomputable def c619trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873902538) c619trlll c619trllr
noncomputable def c619trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f9952fb65e3e6401ed979f99007b65e3e654bed978f99539465e7e643dd1978f995f7465e7e657dd1979f99539465e
noncomputable def c619trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3dd3998f99729c65e7e65ca71978f996e9c65e7e65bbed978f9972fb65e7e65cbed979f996e9c65e
noncomputable def c619trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071979148894) c619trlrl c619trlrr
noncomputable def c619trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071878981214) c619trll c619trlr
noncomputable def c619trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97d394e667e5f7dd3998003d394e66011f4e53998047df74e663e5e3dd3999f978f74e66000f7dd3998f97df74e66
noncomputable def c619trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97807bcb37e5f7dd32ccf97d394cb37e5f4e532cdf978f74cb3228e000120df978000cb33e5e3dd32ccf97df74cb3
noncomputable def c619trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171059392102) c619trrll c619trrlr
noncomputable def c619trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97f29ccb37e5fcbef2ccf97ee9ccb37e5fba732cdf97eefbcb33e5f4bef2cdf97d2fbcb33e5fbbef2ccf97f2fbcb3
noncomputable def c619trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23ca7334c008ee9ccd3000fca7334c003f2fbcd3011e01ef34c003d2fbcd3000fbbef34c003ee9ccd3
noncomputable def c619trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171091930291) c619trrrl c619trrrr
noncomputable def c619trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170972257459) c619trrl c619trrr
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19209342566) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 617655945790) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe539ba7397deefba5f601ee9cbdf771eefca5f74bd394bee83dd00018000), (unpackWindows 12 3 5 0xcbf247e407c80117e5e7cbc047808a228e001c0020000), c619t⟩
theorem c619tllll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllll.values = true := by
  decide +kernel
theorem c619tlllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlllr.values = true := by
  decide +kernel
theorem c619tlll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873969104) c619tllll c619tlllr (by decide +kernel) c619tllll_closed c619tlllr_closed
theorem c619tllrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllrl.values = true := by
  decide +kernel
theorem c619tllrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllrr.values = true := by
  decide +kernel
theorem c619tllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503841430512) c619tllrl c619tllrr (by decide +kernel) c619tllrl_closed c619tllrr_closed
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503853893996) c619tlll c619tllr (by decide +kernel) c619tlll_closed c619tllr_closed
theorem c619tlrll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrll.values = true := by
  decide +kernel
theorem c619tlrlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrlr.values = true := by
  decide +kernel
theorem c619tlrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171059404261) c619tlrll c619tlrlr (by decide +kernel) c619tlrll_closed c619tlrlr_closed
theorem c619tlrrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrrl.values = true := by
  decide +kernel
theorem c619tlrrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrrr.values = true := by
  decide +kernel
theorem c619tlrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33540782654) c619tlrrl c619tlrrr (by decide +kernel) c619tlrrl_closed c619tlrrr_closed
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553076650) c619tlrl c619tlrr (by decide +kernel) c619tlrl_closed c619tlrr_closed
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2397666789) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trlll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlll.values = true := by
  decide +kernel
theorem c619trllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trllr.values = true := by
  decide +kernel
theorem c619trll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873902538) c619trlll c619trllr (by decide +kernel) c619trlll_closed c619trllr_closed
theorem c619trlrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlrl.values = true := by
  decide +kernel
theorem c619trlrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlrr.values = true := by
  decide +kernel
theorem c619trlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071979148894) c619trlrl c619trlrr (by decide +kernel) c619trlrl_closed c619trlrr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071878981214) c619trll c619trlr (by decide +kernel) c619trll_closed c619trlr_closed
theorem c619trrll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrll.values = true := by
  decide +kernel
theorem c619trrlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrlr.values = true := by
  decide +kernel
theorem c619trrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171059392102) c619trrll c619trrlr (by decide +kernel) c619trrll_closed c619trrlr_closed
theorem c619trrrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrrl.values = true := by
  decide +kernel
theorem c619trrrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrrr.values = true := by
  decide +kernel
theorem c619trrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171091930291) c619trrrl c619trrrr (by decide +kernel) c619trrrl_closed c619trrrr_closed
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170972257459) c619trrl c619trrr (by decide +kernel) c619trrl_closed c619trrr_closed
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19209342566) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 617655945790) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 744784477
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320ff80c100c3c300030cfd
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 747984477
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cc3fe33fbcfe3ffbc32f3f40320304030f0c000c33f7c3e
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 757584477
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303f83fe00c83c133f403e0f3000c03300f000c3c300fc00c1
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 760784477
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e33f403203f83cc030400c00c3c3003303c1
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 767184477
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cbc03ecc3f400c10c3f400320cf30f0ccfc330000c000c0f030fc033f3cc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3fcfcf33f33cfcc0ff3fc3cf30333c3cfc3fef03f803fe0c0cc33f3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8386392477
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c300f0c33c03f2000c800f20c0cc0cc103c3000c10003000303c0c00f3000c3030fd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 16066392477
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03230cc0c100c3c300030cfd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 18626392477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff00c8cfdf3f400c00c3c300304c33
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1039040477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303300c100c00f000303c1
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1055040477
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303300c100c00f000303c1
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1061496477
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1061504477
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cdcf30fcc03040ccc33000c00c0c3030303cc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3f8c33ccc8f3200cb0320cc803e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1061512477
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc003043ff00003000cc033c03cf0000c030300c3c033f0
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0f3e0c0cc0333000c8003e0033403cd03f34033e
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1061568477
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1061576477
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1061592477
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c30333f000c0c300fc0ff0
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04fcc33303cccf300c1
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c635tll c635tlr
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe30cf03ec0c803ecff40fdc3f43fd00c80fe
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1077440477
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f0403200f80cc00c00f000300c1
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1087040477
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff803e03f8c330f043cc030400c00c03f00330032
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1141464477
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03300c100c00f000303c1
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1151064477
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 2370288477
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100c33030c30c30c330000300330000c0c030c0cc0c00c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300fc00c800f2c03c800cdc0334ccc1033070cc10f3040032
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 3650288477
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000400c100c33030c30c30c330000300330000c30030c0cc3000c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f000c800f2c03c83cc1003370cc1303040cc13330700cd
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 4930288477
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd0330400cd30334000c00c303330000c00330cccc000c1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f033c8ccf2300c800f2303c83033
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 6210288477
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030430c1c0c30c30c00304000c300330330000c0033030cc0030c
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f003cb00f2300cf00cd000c83cc1c3304ccc1003370032
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8770288477
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c830c00c033000300c1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30fc8c333cccff3
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 10050288477
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830d03343cd0c300c100c0330003000d
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf303c83f230ccff3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 12610288477
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83cd00c83320c300c100c033000300cd
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f30ccf3333ccc0f
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 15170288477
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc00320033430cd003c8030c003040330000c0f030000300cc1
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 16450288477
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0307c30c00c33030c3c007c330000300330000c3c030c0cc3c00c
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc303fc00c800f2c03c800cdc0337ccc1033070cc13f3040032
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 17730288477
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdccc3000c103304030c000c0033000030330c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fff0330c0fcc0f2000c8f032003c83033
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 19010288477
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3300c0c3330c3cc3f3000c0330ccc000c
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdc304cc1f304ccd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33c3c83f200c833203cb3f2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 22850288477
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c830c00c033000300c1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30fc8c333cccff3
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1093496477
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1096696477
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c330f040cd00c80010c0400c00c00f003300c1
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1099896477
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1103096477
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303340320038301030400c00c00f003303c1
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1109496477
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1112696477
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c330f040cd00c80010c0400c00c00f003300c1
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1115896477
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1119096477
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303340320038301030400c00c00f003303c1
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1125496477
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1128696477
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040ccc330c01c3c000c00c303003c300c
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0cdc3340320f073c103070c13304fc1
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1135096477
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1141496477
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1144696477
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1151096477
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f8301030400c00c00f003303c1
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 2370312477
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c10c304030cc0c30000c000c0c03030030c30c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccf0032003cb00cd0f30400cd000cb00f2
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 3650312477
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303040cc13000400c1c0304030cc0c30000c000c30030c0030c30c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccc0032003c800cd333043cc1c033700f2
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 4930312477
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f203334cccd000c80cc100334030c000c0000c00304c0cd
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333033c8ccf20c0cc3333
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 6210312477
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3304ccc1c030430c103307030c30c30c00c000c0000c00c3000c1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccc00f2c03c800320033700cdc00c8c033
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8770312477
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f340320cc80c100c000c0c300cd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf330cc3333cccff3
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 10050312477
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c80cd0f34032030400d00c000c0c3030d
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf300ccc330cccff3
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 12610312477
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200cc0320cc80f203040cd00c000c0c303cd
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f0cccf3333ccc0f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 15170312477
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86b33f3e7e21aca6cf9f86eb33f3e7e21ac80039f80020f9fb4f1bac80039f86eb29b3e7e00080e7ed3c002004db4f35568e7ed3cd55a00014300000000180d57a0000600002000050cd55a04db4f3556be7ed3c
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1baa8003f75ab75e7cfd9410d79f3f65ab7567cfd96add0073f65043401cfd9410d59f3f6586ab3f3fcd61aaa6cff356eab3f3fcd6ad50009b1d00009b3e0440450009b1d6eaa9b3fcd40004fcf841
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd55a04d9eae1aa8000ea7000804d9eadaa380004830435e7cebe88a380004836eaa0003a9c10d59f3afa043401cebeaadd59f3afa04340026b680450000382ab540000e0aadd0009adaab7401cebeaadd79f3afa
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x83e7e7eb002039f9faf556be7e7eb0435e7fb35c10d59fecd7ab75e7fb35f5568e7e7eb043401fb35e1aacfcf6cfab7401fb35e1aaa6cf6cf86aa000db3dbaaa6cf6cf6eab3f3db3eadd59fecd7
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901194131151) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313510993781) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9f873f0136f3e767cc039cfcf4d9e00240018000), (unpackWindows 10 3 5 0x10d55ba86aadd540086aadab5402280020000), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901194131151) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313510993781) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 16450312477
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330700c13c00400c13c304030cc0c30000c000c3c030f0033c30c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ccc303f0c0cc0333c0ccf0032003cb00cd3f30400cd000cb00f2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 17730312477
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c8f0cdfc3340032003040cc1000c0000c00c3000cd
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff03f0ccfcf33ffc0cc03333c3cbf0f20c0cc303f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 19010312477
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3f230cc332ff3403203c83cd3337ccd0304030003030c0334fcd
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf33ccff33f3cfc3f
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22850312477
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f340320cc80c100c000c0c300cd
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf330cc3333cccff3
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1141544477
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e30cc0fd00c803e03300c100c00f000303c1
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1093568477
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e03f403203383cc030400c00c03f003303c1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1096768477
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043cc000400c00c00f00fc00cc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803200f40fd0ff400e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1099968477
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e03f403203383cc030400c00c03f003303c1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1112768477
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f380320f040fd00383010f30001003003003c03f003300c1
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1115968477
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040cc00c03f000303cc
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc0ce00c833200383ce
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1125568477
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1128768477
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cf330cc0f30c01c030ff000303f000c3030cfc00cc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f8ffd00c80fe0ff70fd33f4c3dcf04fc103f73fd
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1131968477
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cc3fc3ff000c03f0cfc000c
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc103f70fd0f073c1ff300c1c304fc1
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc3200f8c3efff40320ff73fd3ff4c32
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1141568477
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f80fd00c80fe03040cc0f303f000c00f000303c1
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1144768477
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e03f403203f83cc030400c00c03f003303c1
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1151168477
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330cc0f303f803200f83fe0f043cc030400c00c03f003300fd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1093576477
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1096776477
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c800e00040c100c000c03303c1
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1099976477
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1103176477
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303043c100c000c03300fd
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1109576477
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1112776477
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c800e00040c100c000c03303c1
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1115976477
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 1119176477
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303043c100c000c03300fd
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1125576477
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1128776477
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c330c01030700c00c303000300cc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80fd0f073c13f070fd
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1131976477
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00c83fd33f7cfd3ff40c10f040cc00c000c0f300fd
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef0c803ef0fbcfe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1135176477
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200f80c100c000c03303c1
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1141576477
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c00f000303c1
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1144776477
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200f80c100c000c03303c1
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1151176477
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300fd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 2370384477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2c3f70c103f700c00c000c0304032
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 3650384477
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c000cc0070c1
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333cff2f3c83f2cfcbff2
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 6210384477
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c0333fcbff230cc3f2c3f4032c30403000300c103f73f2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 12610384477
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80320cc80f203040fd00c000c0c303fd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f30ccf3333ccc0f
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 15170384477
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc803203f70fd03040300033c0cc307032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1093592477
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380c10f040cc00c000c0f300fd
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1096792477
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f043cc00c000c0330001
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3303cc0ce0ff403200383ce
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
noncomputable def c712M : Machine 4 := unpackMachine4 1099992477
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380c10f040cc00c000c0f300fd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 1112792477
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc043cc000400c00c00f00fc00cc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce30cc00e0f040fd00c80ce
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 1115992477
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c103f43cc00c000c03300c1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3ce0cc800e0338c33
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1125592477
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c133300ccc33000c00c0c3030303cc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb03200fb3fdc3f43fd00c80fe
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1141592477
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8c3300f80fd00c80fe03040cc0f303f000c00f000303c1
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1144792477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0fe00c803e0ff80c10f040cc00c000c0f300fd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 1151192477
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff803e03f8c3303f40c10f040cc00c000c0f30032
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 1160768477
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3300f40320038001030400c00c00f003303c1
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 2453440477
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100c33030c30c30c330000300330000c0c030c0cc0c00c
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300fc03c800cec03380032c00c8ccc1033070cc10f30400f2
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c721M : Machine 4 := unpackMachine4 3733440477
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000400c100c33030c30c30c330000300330000c30030c0cc3000c
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300fc03c800cec03383cc1000cb0cc1303040cc13330400f2
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 16533440477
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0307c30c00c33030c3c007c330000300330000c3c030c0cc3c00c
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc303fc03c800cec03380032c00cbccc1033070cc13f30400f2
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 17813440477
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32ccc3000c103304030c000c0033000030330c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fff0330c0fcf0ce003c8c0f2003383033
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 19093440477
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0330c0fc30ce003c800ce0c0cc00c103304000c000c0033000c300032
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1176640477
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c330f0403200380010c0400c00c00f003300c1
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 3743040477
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf20f3cb0cf2000c80cf2333cb00c130307000c000c0000c00307c0c1
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f30ccfc333ccc3c303300ccc00ce3f3cbfcf2c033b0333
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 16543040477
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf2c33cbf0c1000cb00320030700c1000c0000cf0030f0c1
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ffccff0333f0ccc333fc033830333f3cbfcf2003380333
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1192776477
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0300cc00c303000330cc
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03e03fb0fe03f70fdcf04fc130f4032
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1205440477
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e0f0403203f80cc0f303f000c00f000300c1
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1208640477
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c803e03f80c100c000c03303c1
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 15291840477
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fc0fe3fcbff2c3f83f200cb03203040300033c0cc3073f2
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 15295040477
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c000cf033ccc
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fbff2c0fb3f200cb0320fc8ff2
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfffe0ffb3fe3ff8c33
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 5109440477
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03200f8c3303300c100c00f000303c1
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 8898240477
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c833203c830c00c033000300c1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cc0f3ccccf33fccf0f
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 10181440477
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c800e033030100c00f000300c1
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 10184640477
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0cf0f0403200380010c0400c00c00f003300c1
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 10187840477
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c800e033030100c00f000300c1
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 10191040477
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040010c040c100300cc00c00f00fc03cc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cf00ccc3300380ce0f380f3
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 10197440477
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c800e033030100c00f000300c1
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 10200640477
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0cf0f0403200380010c0400c00c00f003300c1
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 10203840477
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c800e033030100c00f000300c1
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 10207040477
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00fcc0ff30c0cc000e000cc00f300f04030100304000c000c000f0003300032
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 10216640477
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040ccc330c01c3c000c00c303003c300c
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c03200f8c330f073c103070c13304fc1
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 10223040477
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c803e033030100c00f000300c1
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 10229440477
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c803e033030100c00f000300c1
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 10232640477
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c803e033030100c00f000300c1
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 10239040477
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043cc0c0400c00c00f00fc00cc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fcc3fe00c803e03f8c33
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 16578272477
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330700c00c30300030c01
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccf300cb03330cf03f
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 17909440477
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303fc03200f8c3e03300c100c00f000303c1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 21739840477
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32ccf3000c103f0403cc000c003f00003033cc
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fff033003fcc0fe0c0fb303e003f83033
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 22981440477
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc0c100c000c03303c1
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 22984640477
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0320038c3300040c100c000c03303c1
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 22987840477
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc0c100c000c03303c1
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 22991040477
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x383c100c83cc00c000c03300c1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0f30f3803330cc3f3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 22997440477
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc0c100c000c03303c1
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23000640477
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0320038c3300040c100c000c03303c1
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 23003840477
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc0c100c000c03303c1
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 23007040477
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3003fc00f3000cc303300fcc03c1000c800cc000c0000c00304000e
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 23016640477
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c330c01030700c00c303000300cc
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fc0320f073c13f0403e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 23023040477
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c803e30cc0c100c000c03303c1
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 23029440477
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03200f8c3303300c100c00f000303c1
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 23032640477
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c803e30cc0c100c000c03303c1
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 23039040477
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff30cc0fe0ff80f300c80c10f040cc00c000c0f3003e
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8960477
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03043c100c80cc00c00f00030001
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 79360477
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 143360477
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c100c800e033000100c00f000300c1
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 207360477
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 271360477
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 399360477
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 463360477
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c100c800e033000100c00f000300c1
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 527360477
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 591360477
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 719368477
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c1033403200300cc00c0c3003c00c1
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 719376477
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cc0cd0f0400d00c80cc00040f000c0c3000300c1
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 719384477
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c1033403200300cc00c0c3003c00c1
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 719416477
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 719424477
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c001d4d1528800753454a23b55aa000736d56a854a2db55aa000200076a854a2001daa0002000050c00000000601524800018054a200014300070ed56a8
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22a900edb4572a56ab6d162a90003b2500016ab5ce5ca900edb450000000c80400000ed71154a23b554d000736d553454a2db554d1ca90003b25
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894602036) c777tll c777tlr
noncomputable def c777trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39401da55a5150076956945476dab280e555b6aca945556dab280e50076aca945401dab280e5000091e01140000e0a5150000382945400024780e51db6aca
noncomputable def c777trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca95aad8db8aa56ab636e2a900038db72a403b636e2a900ed8db72a4000120e2a90000483945476da5580e555b6956945556da559ca900038db
noncomputable def c777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61502875990) c777trl c777trr
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381922884421) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2adb1db600ecdb5476adaad01da001c0018000), (unpackWindows 8 3 5 0x8aa4e549528800e945407280020000), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894602036) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777trl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trl.values = true := by
  decide +kernel
theorem c777trr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777trr.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61502875990) c777trl c777trr (by decide +kernel) c777trl_closed c777trr_closed
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381922884421) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 719432477
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10ffc0000c0033030f0000c03030003c033f0
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003300ccc00320033403cd03f34000e
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 719448477
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c103330cc3330cf000300f000c0c30c3c0c0c
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cc032c0c800ec3f43fdcf04fc103f73fd
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 719456477
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c103330ccf0070f00030c3000c303003c300c
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0fdc3f40323f07fc1f3043c1cf04c3d
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 719464477
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103330cc03070f000c0c3003c000c
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330038c0e00cf0fdcf04fc103f4032
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 719496477
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3c103f403200300cc00c0c3003c00c1
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 719512477
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13333ccc030400c03300f000c0c30c3c30cc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff300cc3f3cfcc03200380fd3f07fc1c3f700e
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 783360477
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0300ccc3330f000c303003c000c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc032003b3c1c304cc10f04fc1
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 847360477
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03230c800e03300c100c00f000303c1
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 911360477
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc032003803303300c100c00f000303c1
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 1039360477
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0403200380cc00c00f000300c1
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 1103360477
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0403200380cc00c00f000300c1
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 3727360477
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00ce000cc00f203f0400320003800c100f300001000300030003c003f00033003c1
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 16527360477
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fc303f030fc300f0000c0c030003c0c0f0
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c130f3030010030403cc0033300cc3033303cc
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32c3f04cfc10ff0433c100f0703c130f040fc1
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff00ce000cf000e003cb00f20003800ce
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 17807360477
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00ce000cc00f2000c830320003803c100f3000c1000300030003c003f0003300fc1
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 1231360477
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000380033003cc00c100f04000c000c000f0003300032
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 287360477
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0403200380cc00c00f000300c1
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 799360477
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0300ccc3330f000c303003c000c
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300c800e00cf3c1c304cc10f04fc1
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 927360477
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc032003803303300c100c00f000303c1
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 2597792477
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf800f0f040cd00c80cc00040f000c0c3000300c1
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 15397792477
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300700c03330cc03c30f000c303030c000c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cd00c803ecf04fc1c304cc10f040cd
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 101832477
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 165832477
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c0c3c1033403200300cc00c0c3003c00c1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 229832477
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc000cc3c0cf000c0c3003c03f0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f073ccc330ccc0f30fcc
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c80f2c3cb3cd03370cd0f34032
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cff8303cc0f0fe00fb03e03f83fe
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 421832477
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300c0fc33f03fc00f0c3c0c3000c30303cc0cf0
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c801tll c801tlr
noncomputable def c801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83cdcf340cdcf04fc1c334032
noncomputable def c801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf030ffb3fe0c0f33e03fb03ecfc803e0cfb0fe
noncomputable def c801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c801trl c801trr
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801trl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trl.values = true := by
  decide +kernel
theorem c801trr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801trr.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c801trl c801trr (by decide +kernel) c801trl_closed c801trr_closed
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 485832477
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0c003300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13004001c0040c1cf30ccc0f300cccc30f0cc330fcc
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f20cc8032c0cb3320f340cdc33400dcf04fc1c0373cd
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c003c00c3030ff80fec3f833e00fb03eccfb3fe
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 549832477
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030ccfc0ff000330f033c0f3000c0c3003c03f0
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c10f333cc03330cc3330fcc
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f200cb032c3343cdcf34c32
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3fecff8303ccf80fe00fb03e0cfb0fe
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 613832477
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30400cc03330000c0cfc03ff0030300cf0003c030f00ccc000300c0c03c300fcc03cf0
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c0c0300c0c0f3e030f8033e0000c0f32030c8033203f3400cd0333403cd000c8003e
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 741832477
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303ff00003030f0000c03030003c033f0
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003e00ccc0fcd00f0400cd00f340032
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 805832477
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1c3300c1c30400cc0300f000c0c30c3c00cc
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccc03e0ccf33303370cdcf04fc1ff04032
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 869832477
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc0030c0c03330f000c0c3003c0cf0
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c10f333cc3f330c1
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8032c3343cdcf37032
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3fec0f80fec3fb3fe
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1061832477
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04fcc03070c133303cc3c300ccc3333cc
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fc8332ccc80f2cf3403203370cd0f37032
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1125832477
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0ccfc0ff000330f033c0f3000c0c3003c03f0
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13f300c1c304ccc0f300cccc30f0cc3333cc
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f20ccb33203cb3cd00cb0cd3f040cd0f37032
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1189832477
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030ccfc0ff000330f033c0f3000c0c3003c03f0
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c10f333cc03330cc3330fcc
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fcb33203cb0f200cb032c3343cdcf34332
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3fecff8333ccf80fe00fb03e0cfb0fe
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1253832477
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30403c10003000cc033303cf00cfc000f0000c030300c3c03ff0
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc033303ccc0cf3000f8033e00f340fcd000c80f3e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 2597872477
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103330ccc0070f000c0c3003c000c
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03200f80fd0f073c13f070fd
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 15397872477
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01030700c03330cc03c30f000c303030c000c
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fc0fdc3f4032cf04fc13307cc10f07fc1
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 101912477
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c3c103f403200300cc00c0c3003c00c1
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 165912477
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c3c103f403200300cc00c0c3003c00c1
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 229912477
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073cc33303cc3f300cc0030c0cc3c003030c00f033c30cc
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3fe03fb0fecff803e00cb0320ff4fc103f70fdcff703e
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 421912477
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc0333f033c03f03fc0f3003c033000c0c30ccc30f0
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf30fcc03070cc3330f0c0c3330c03303cc
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8332ccc83fdcff40fdcf04fc1c3f4032
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc30ffb3fe0f0f33e03fb03ecfc803e0cfb0fe
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 485912477
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c13c040c10f04fcc0c043ccc330ccccf33301
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3fd00cb0fdccf40fd0ff7032
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 549912477
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030ccfc0ff000330f033c0f3000c0c3003c03f0
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c10f333cc03330cc3330fcc
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcb3323cc80f200cb032c3f43fdcff4332
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c3ccf80fe00fb03e0cfb0fe
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 613912477
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c100330000c030300ccc0cfc000f0033c03c30000c030300fcc03ff0
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0c0303cf8000303c0c0f32000f80032033f40ffd030c80c3e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 741912477
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c13333ccc030400c03300f000c0c30c3c30cc
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf03e0fcf3f3c3f40323f07fc103f403e
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1061912477
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc33f03fc30f000c0c3003c0cf0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304fcc03043cc03330cc33333cc
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3fd00cb0fdcf04fc103f43fd
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fec0f80fec3fb3fe
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1125912477
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c1c3073cc33303cc3f300cc0030c0cc3c003030c00f033c30cc
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803e00cb0320ff4fc103f70fdcff703e
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1189912477
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc33f03fc30f000c0c3003c0cf0
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f300c1c3043cc03330cc33333cc
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cb0320fc83fd3f040fdc3f73fd
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fe00fb03e03f83fe
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1253912477
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3003f40032000f800cc0030400f0000c030300003003c1
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 40960477
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300c03330f000c303003c000c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc100c83c103070c133073c1
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 111360477
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300c03330f000c303003c000c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03200fb3c1c304cc10f04fc1
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 175360477
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0300c803ecf070c10f04fc1c0040ccc3330f000c00f000300c1
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 239368477
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c030f34032c0c80cc0304cf000c00f000303c1
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 239376477
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c0c803e0f3400d033403203040cc0004cf000c00f000303c1
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 239448477
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3070cc33300c133c000c00c00f0c3c00cc
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0c803ec0fb3fdcf04fc10ff4032
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 239456477
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1c304cc1f0040ccc3300c10030cf0f3c00f000c3030c3c300c
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c0300c8ffdfff70320ff4cfdf3f7fc1cf04fc1f0f73fd
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 303360477
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c032cf04fc100fb0c1c3300c1003003003c30f003303c1
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 431360477
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0403200f80cc00c00f000300c1
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 495368477
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00d00c803e03300c100c00f000303c1
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 495376477
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c3c10034032033000100c00f000300c1
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 495384477
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00d00c803e03300c100c00f000303c1
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 495392477
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03003403200f8001030400c00c00f003303c1
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 495408477
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00d00c803e03300c100c00f000303c1
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 495416477
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c3c10034032033000100c00f000300c1
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 495424477
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00d00c803e03300c100c00f000303c1
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 495432477
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03003403200f8001030400c00c00f003303c1
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 495448477
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04ccc03330cc0304cf000300f000c0c30c3c0c0c
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c0300cb03200fb0fd0ff703d3f0403d03f73fd
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 495456477
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f403200f8fc133043c1cf0403d
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 495464477
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c8c3203300c100c00f000303c1
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 495472477
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 495488477
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 495496477
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03d00c803e03300c100c00f000303c1
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 495512477
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 559360477
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f0403200f80cc00c00f000300c1
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1903360477
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03200f8c0303300c100c00f000303c1
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 3183360477
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c3c100c803e033000100c00f000300c1
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 4463360477
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03200f8c0303300c100c00f000303c1
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 9583360477
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c3c100c803e033000100c00f000300c1
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15983360477
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00f8c0300fcfc133043c1cf04032
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 22383360477
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03200f8c0303300c100c00f000303c1
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 751368477
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300c03330f000c3c3003c000c
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f8fc1c3043c1cf04ccd
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 751376477
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103330cc00070f000c3c3003c000c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200fb00d0f073c13f04ccd
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 751384477
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040ccc3330f000c3c3003c000c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f8ccd0f073c13f04032
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 751424477
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd0c33400c100f0730cd00330000c3c03000f0000c0f0303c3c0f0cc
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfcc30f30c0cf3033cc3cfc33e03cfbc03ef00c8003e00cfbcf3e
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 751448477
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c133300ccc333ccc0030cf0f3c00f000c3c30c3c3c0c
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0cbffd00c803ecff7cfd0ff7fc1cf04fc133f4ffd
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 751456477
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c103330ccf0070f00033c3000c303003c300c
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfdf3f40323f07fc1f3043c1cf07c3d
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 751464477
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3300fbcfd00cbc3e0f040cc03040f000c3c300030cfd
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 815360477
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc333c01c3c000c00c303003c300c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ff0403200fb3c13307cc10f04fc1
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 879360477
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070cc333000c00c00f0c3c00cc
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f80320f073c13f07c32
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 943360477
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03200f8c3303300c100c00f000303c1
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 1071360477
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f0403200f80cc00c00f000300c1
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 1135368477
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03300c100c00f000303c1
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 1135376477
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300340cd00c8001030400c00c00f003303c1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 1135384477
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03300c100c00f000303c1
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 1135416477
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 1135424477
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd03f3400c100f0400cd0003000cc000c000f0033c00ccc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f300cf80f3e00cc80f32000f83033
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1135448477
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040ccc330ccc33c000c00c00f0c3c0c0c
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cc032c0c803ec3f43fdcf04fc103f73fd
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1135456477
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040ccc333c01c3c000c00c303003c300c
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0fdc3f40323f07fc1f3043c1cf04c3d
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1135464477
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300fbcfd00c8c3e03f40c10f0400c00c00f00330cfd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1135496477
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c00f000303c1
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 2479360477
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040ccc3300c1c3c000c00c303003c300c
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc0320f073c13f0403e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 3759360477
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c333001030400c00c00f0c3c00cc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03ecf04fc100c80fe
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 6319360477
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03f8cf200fb0330f043cc030400c00c00f00330032
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 16559360477
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040ccc333c01c3c000c00c303003c300c
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc03e03fb0fe3f07fc1f3043c1cf04032
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 2543360477
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03200f8c3303300c100c00f000303c1
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 5103360477
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03200f8c3303300c100c00f000303c1
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 10223360477
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33033c3c100c803e033030100c00f000300c1
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 23023360477
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03200f8c3303300c100c00f000303c1
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 191392477
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3003403200f8001030400c00c00f003303c1
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 191464477
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c03d00c8c3203300c100c00f000303c1
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 191472477
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c333001030400c00c00f0c3c00cc
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c032cf04fc100f403e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 2879360477
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c3c100c803e033000100c00f000300c1
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 15679360477
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f80c3c30cfc133043c1cf04032
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 767424477
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc00304300c0fc3000cc033c03ff0000c000f00c3c0000c
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033cccff2000f80f3e300c80f3200f340fcd000c8c3f2
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 767432477
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330000c0c03033f0000c000f00c3c03ff0
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc003e03ccc003200f0403cd03f34c032
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 831392477
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc03ec0cc0f33f04c0d33043c1cf04032
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 831464477
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ccc03040cc00c00f00030ccc
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc03ef0f4032f0cb03e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 831472477
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040ccc333c01c3c000c00c303003c300c
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03200fbc333f07fc1f3043c1cf04c3d
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 2239360477
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0300ccc3330f000c303003c000c
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80f3c3ccfc133043c1cf04032
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 3519360477
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070ccc00400c00c00f0c3c00cc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cc0320f073c13f0403e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 16319360477
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040ccc333c01c3c000c00c303003c300c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03cf0f33f07fc1f3043c1cf04032
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 10371144477
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33203cf400320c0c8003d000c0000c00304033d
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c00c30c3c833f20ffc80cc3
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 11651144477
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c8303030c03d00c000c0304032
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 143968477
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c300f40320038001030400c00c00f003303c1
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 175968477
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c333001030400c00c00f0c3c00cc
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c032cf04fc100f403e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 230304477
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0003000c10033433f0000c030300c3c03ff0
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c0f3e0030c003e000c8033203cc8033e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 230312477
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c334032c0c80c1c30400c00c0c3030300cd
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c30ccc30f0f3033c0f0fec0f80fe0c0c0c3
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 230392477
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403230300c100c0c3000330c1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c3c0f80fec3fb0c3
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 7916640477
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80cc1000c8030c000c003300003000c1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c03c30033c00fe003c8003e0c0f800c3
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 9196640477
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 20716640477
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff0030c00ff0c0f8f032000f800fe000c800c103f04000c000c003f000f303032
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 21996640477
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3200f80c303043c100c000c0330032
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14339088477
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ccccc0000c0c0300330000c03030cc0c03330
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cc10cc33330c0030400cd
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c00c30c30c0cf2300c800f2303c8ccf2
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc03f0cf0f33c3000fc00ff
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 14339104477
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0003000c10033433f0000c030300c3c03ff0
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc003f00cfc00c3000c8033203cc80cc3
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14339112477
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c8303030c0c100c0c3000300cd
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 14339192477
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403230300c100c0c3000330c1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff3c3c30ccc30f0cfc3
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 20745440477
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc3c100c800e033000100c00f000300c1
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 20777440477
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccc330c01c3c000c00c303003c300c
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f80c3c30cfc133043c1cf04032
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 20780640477
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc100f3000c100f04000c000c000f000fc000cc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0030c003f003fc303e0c0c8f032000f800fe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20783840477
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3300c1c30400c00c00f0c3c00cc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300c0c3c30c0033f0403200fb003
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 387040477
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c33203c83f20c300c100c03300030032
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 457440477
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c0c10f04032033000100c00f00030301
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 463840477
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30f0403200380010c0400c00c00f003300c1
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c920M : Machine 4 := unpackMachine4 486304477
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003010ffc0000c003300cf00f3c000f0000c030300c3c033f0
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc3000f8033e03cf8003200cc803cd00f0400cd03f340f32
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 486312477
noncomputable def c921tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c921tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c921tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c921tlll c921tllr
noncomputable def c921tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c921tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c921tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c921tlrl c921tlrr
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c921tll c921tlr
noncomputable def c921trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cdc03430dcc370cd
noncomputable def c921trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f200fb0f20ccb33203c83f2
noncomputable def c921trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c921trll c921trlr
noncomputable def c921trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3feccf80fec3fb3fe
noncomputable def c921trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cc0cf03030ccc3
noncomputable def c921trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c921trrl c921trrr
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c921t⟩
theorem c921tlll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlll.values = true := by
  decide +kernel
theorem c921tllr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tllr.values = true := by
  decide +kernel
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c921tlll c921tllr (by decide +kernel) c921tlll_closed c921tllr_closed
theorem c921tlrl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlrl.values = true := by
  decide +kernel
theorem c921tlrr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlrr.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c921tlrl c921tlrr (by decide +kernel) c921tlrl_closed c921tlrr_closed
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trll.values = true := by
  decide +kernel
theorem c921trlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trlr.values = true := by
  decide +kernel
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c921trll c921trlr (by decide +kernel) c921trll_closed c921trlr_closed
theorem c921trrl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trrl.values = true := by
  decide +kernel
theorem c921trrr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trrr.values = true := by
  decide +kernel
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c921trrl c921trrr (by decide +kernel) c921trrl_closed c921trrr_closed
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 486344477
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0c040f000c0c30f0c000c
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3ef0f803203f4cfdf3f403e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 486392477
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c13c040c10f04fcc0c043ccc330ccccf33301
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3fd00cb0fdccf40fd0ff7032
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 489440477
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040ccc330c01c3c000c00c303003c300c
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03200f80c30f073c103070c13304fc1
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 1772640477
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 5612640477
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f00f803230c800303040010c0400c00c00f003303c1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 8172640477
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc100f30030103c04000c00c3000f0000c0033000fc000cc
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c30cf003f800c300f0c00f2000f8303203f0400323c0c8303e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 9452640477
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 10732640477
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc0c040c1003030c00c00f00fc00cc
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f23ccbf3230cbc320cc80f2
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80c30f0cccf
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 12012640477
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100c83010f30001030400c0c300f000c03300fc00cc
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e0fc8ff2ffc80f233c8f32f0c8332fccbcf2
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c33ffbffe000ccfef3fbf3e0cf8f3e03f83fe
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cf0ffc3fc0f003cc0f0c3c0cf
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 20972640477
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c100f30030100304000c000c000f000fc000cc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff003f800c3003fc003e000c830323c0c8303e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22252640477
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00c8c3200f8301030400c00c00f003303c1
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23532640477
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320fc803203043c130c80cc0f303f000c00f00030301
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c3fff80c303ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 24812640477
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30c83c100cbc320c040cc0f303f000c00f000300c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff030cffefffbcfe03f8cfe0ff83c3
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 495848477
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 495856477
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0400d00f80010c0400c00c00f003300c1
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 495864477
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 495872477
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f800d00c800303040010c0400c00c00f003303c1
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 495888477
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 495896477
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0400d00f80010c0400c00c00f003300c1
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 495904477
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 495912477
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f800d00c800303040010c0400c00c00f003303c1
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 495928477
noncomputable def c943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c30330f000c0c3003c0cf0
noncomputable def c943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04f013330301cc040c1
noncomputable def c943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c943tll c943tlr
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f03ec0c803e300f3fdc3f43fdccf403dc0f433d03f4032
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tll_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tll.values = true := by
  decide +kernel
theorem c943tlr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tlr.values = true := by
  decide +kernel
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c943tll c943tlr (by decide +kernel) c943tll_closed c943tlr_closed
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 495936477
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c330c010c0400cc0300f000c3030c3c00cc
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c300c803e300cfc100f43c1c304cc1cf0703d
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 495952477
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 495968477
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 495976477
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 495992477
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 799904477
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c030c0100c30300033c01
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc03300c800ec03b033
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 14851112477
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cc1f304c0dc0300c100c0c3000330c1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300fcf3300c8333cccff33
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 783976477
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0300cc00c303000330cc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc00e00cc0f303f70fdcf04fc130f4032
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 815976477
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0300cc00c303000330cc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03200f8c3330f40fdcf04fc1ff070fd
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 799984477
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c000cc0330c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff3303cf333033b0ce0cccf33
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8451192477
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf430c00c033000300c1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3f200c833203c80f3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 12291192477
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c000cc0330c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ff330ccf3333ccc0f3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 9807840477
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103040ccc3330f000c00f00030301
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f30038c0e3f0403230c8033
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 22607840477
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070cc00c000c03300c1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fc03330c800e303b033
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 870304477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334fff00003000c10cfc0f3f0000c0f0300c3c03ff0
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f3e0fcf800f303cc8303e03f343fcd000c8033e
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 8556640477
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032f0c80f23c33f0c00c000c0c300c1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c0f3f0f8cfef3f83f3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21356640477
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f3030403200c000c0f33c32
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8559840477
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0320304032f0c830c3c30c0c00c000cf033f0c
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff30fccff3f03c0f333cfcfef0f8cfef0cfcf3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21359840477
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100c8fccff300c1c3303cc00c000c03333cc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f3c3ccc3fc3f8c3300f8c3e03fbc33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 14979088477
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0320304ccdf33430c3c3000c00c3c30f033f0c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff330ffc3ff3cc3f3c3c80f333ccff3
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 14979096477
noncomputable def c964tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e767d90f26b9d9f643c62e601d90f26b9807643c001967d90f18b9800040c9ae600010326b98000180000000006008b9800018000080001030006007643c
noncomputable def c964tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b9da967d09ae76a59f418b9d9f67d09ae767d9f400065a967d062e601d9f426b980767d062e76a590f26b9da9643c001801d9f4000659f67d0
noncomputable def c964tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1705600060) c964tlll c964tllr
noncomputable def c964tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b3d8c40003ecf63100196a5a8b58b9da96a2d9ae76a5a8b400659f6a2d62e767da8b58b98076a2d00003b518440020076a2d9ae601da8b66b9d9f6a2d
noncomputable def c964tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735d2cfb4d03163b52d340c5becfb4d5cd6fb3ed340c5d2cfb4d5cd6000ed340c58ecfb4d0000fb518c400052d46310116000ed357358ecfb4d
noncomputable def c964tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86832689) c964tlrl c964tlrr
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c964tll c964tlr
noncomputable def c964trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x310fb3e3697343ecf8da5cd0000e3680c40ecf8da5cd03b3e36804400003825cd00000e080c5d2d4b4d0316fb52d35735bed4b4d5cd74b52d340c400038da
noncomputable def c964trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x200075a362e6001d68d73452d48da0116000267d735800099f0310fb523697343ed48da5cd14b3e3680c40ed48da5cd03b523680c452d48da
noncomputable def c964trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52700182746) c964trll c964trlr
noncomputable def c964trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc580039c75cd6000e71c0065a915a362e76a4568e6b9da915a3001967c568d8b9d9f15a3001801c568d8b980715a39ae601c568e6b9d9f15a3
noncomputable def c964trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5d2d49c75cd74b5271d7358ed49c70316fb5271d735bed49c703174b3e71d735d2cf9c75cd63b3e71c0c5becf9c75cd6fb3e71c0c58ed49c7
noncomputable def c964trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53031532999) c964trrl c964trrr
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661134923171) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594924813133) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb0076a5a8fb5076a52cf7d9e3b3c0018000), (unpackWindows 8 3 5 0x9ae6c5cc0062e6b0316022c0020000), c964t⟩
theorem c964tlll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlll.values = true := by
  decide +kernel
theorem c964tllr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tllr.values = true := by
  decide +kernel
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1705600060) c964tlll c964tllr (by decide +kernel) c964tlll_closed c964tllr_closed
theorem c964tlrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrl.values = true := by
  decide +kernel
theorem c964tlrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrr.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86832689) c964tlrl c964tlrr (by decide +kernel) c964tlrl_closed c964tlrr_closed
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trll.values = true := by
  decide +kernel
theorem c964trlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trlr.values = true := by
  decide +kernel
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52700182746) c964trll c964trlr (by decide +kernel) c964trll_closed c964trlr_closed
theorem c964trrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrl.values = true := by
  decide +kernel
theorem c964trrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrr.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53031532999) c964trrl c964trrr (by decide +kernel) c964trrl_closed c964trrr_closed
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661134923171) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594924813133) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21420640477
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800c103f0400cc000c003f00003003cc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc303f003fc00fe3c0c8003e0c0f800f3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 22659088477
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f3430c00c033000300c1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f303c83f203ccc3f
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 22659112477
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20ccc3323f3403203c80cd333430c00c000c03043cd
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1033472477
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc00ce000cc003203f04000d0003800c100f300001000300030003c003f00033003c1
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1033552477
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f300038003d000c800ce0030403cc00004000c000c003f0003300fc1
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3599840477
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30003c0fc1000c800ce00f300001000c003f00003000c1
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 18959840477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3033003cc00ce000c8000e000cc03c100f3000c1000300030003c003f0003300fc1
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1062240477
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30f3000c8c032003f803cc00304000c000c003f00c0300fc1
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1065504477
noncomputable def c973tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033f033fc303f0000c0c03000fc0c3f0
noncomputable def c973tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3303cc30f30cccc30030cf0c3033003cc
noncomputable def c973tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c973tlll c973tllr
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3343f0d0c3343fc1c3f04cfc10c03433c10c3043cc100304cfcc0c0043f01c03040fc1
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c973tll c973tlr
noncomputable def c973trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3cc8003203f370fcd0ff370032
noncomputable def c973trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8033ec0cf80c3ec3fc8003ec00fb0c3e
noncomputable def c973trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c973trll c973trlr
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccccf30f3cc0cf3c03ccc0f3c33cf0ffec0ff80ffec33f800fec03f80cfe00ff800f3
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c973t⟩
theorem c973tlll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlll.values = true := by
  decide +kernel
theorem c973tllr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tllr.values = true := by
  decide +kernel
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c973tlll c973tllr (by decide +kernel) c973tlll_closed c973tllr_closed
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trll.values = true := by
  decide +kernel
theorem c973trlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trlr.values = true := by
  decide +kernel
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c973trll c973trlr (by decide +kernel) c973trll_closed c973trlr_closed
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1065584477
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc303d000c800fe00f3000c1000c003f0000300fc1
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 6188640477
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0330c3f00003000cc303c003f0000c000f0c03c303f0
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c100f0703c130f0400c100f3303cc30f3300c1
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8003ec00f8303e000c83032c3f04cfc10ff04f032
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3003c00cfc033f00f3000cf0033003cc000f
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 8748640477
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x441f6da6404107db699114c80f6a4c223203da93208c80f6a4ca53203da9300081f6d5a000207db50b000000ed79000000000600002000040c00087db568000200ed43c
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcce60000e0919980003820001b6ae0440006dab84101100000e0810400f6a640000000c80694a1f6da6482287db699114a1f6da64011003da9900001daf201
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 586832861796) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x299a0007dda8232001e7ba08a0007ddaa52803ef2d888a0007dda4668001f76888a00fbcb6822803ef2d80440007cb6a666000267888c800099e041003ef2d914a00fbcb6
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x453203edb4e94c80fb6d3041003edb4c88c80fb6d3823203edb4c88c8007b4f8232001ed3d1998007b4fa532001e7b800200076a3a666001ed3c04400fb6d3
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1188766448110) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209435949470) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eda03b40038000), (unpackWindows 15 3 5 0x14a6514cc11922334a5114a411422294ccd1998010041002200020000), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 586832861796) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1188766448110) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209435949470) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 11308640477
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c10f040320c300cc00c03f000303cc
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 12588640477
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3203043c100c830c03303f000c00f000303cc
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3fff80330ccfcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303fc0f0c3c0cf
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 15148640477
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcb33cc003040fc13c03003cc000c003f00003033cc
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff003ccf0f30c3fc00fe3c0c8303ecc0f8c0fe
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 21548640477
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30ff3c0c8303e003f800c103f04000c000c003f000f300032
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 24108640477
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e00c8c32f0c83cc030400c00c03f003303c1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cc3f303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 25388640477
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f83cc030400c00c03f003303c1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe03cc3fe33fbcfe3ff83f3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 3631840477
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000400c100f3303cc30f30c3f00003003f0000c30030c0fc3000c
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30c03c00fec03f800f333f043fc1303040fc1c3f040032
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 4911840477
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc300f300c800fe003cc00c103f04000c000c003f000f300032
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1097440477
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f04032003800100c000c03300c1
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1103840477
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e00cc0c100c000c03303c1
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 1126304477
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100f04000c003300ccc0f3c033f0000c030300c3c03ff0
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc033e03cf800f300cc80f3200f340fcd000c8003e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1126312477
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdcf04fc103370c13304fcc0f333cc03043c1
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3333ccf3fec3f83fe0ccc0f3
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1126392477
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f73c13f070c13f300c10f043ccc330ccc303003030c000c03333cc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cff80f333cf0fec0f80fec0c83fdcff403200f83fe
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1129440477
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070cc300700c00c303000300cc
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccfc133043c1cf04032
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 2412640477
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3200f80f303043c100c000c0330032
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 6252640477
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f803303cc3c100c80cc00c000c0304c32
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 8812640477
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10330403c100c3000cc000c003300003003cc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c00f300fcc00cf000f8303e0c0c8f032003c800fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 10092640477
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 11372640477
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203043c100c80cc00c000c0c303cc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 12652640477
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc83c100c8c3203303cc00c000c0c300c1
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3ef3c83f2fcc80f233c8ff2
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfffe00cc333f3f83fefcf80fe33f8ffe
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303fc0f0c3c0cf
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21612640477
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0400c100f0400cc000c003f00003003cc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00f3003fc303e0c0c8f032000f800fe
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 22892640477
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3200f80f303043c100c000c0330032
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 24172640477
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc320fc80c10f040cc00c000c0f30032
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f30fcc0ff0ff8ffe03f8cfef3fbffe
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 25452640477
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e30cbc3230f80c10f040cc00c000c0f30032
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1135848477
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1135856477
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f80c10f040cc00c000c000400d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 1135864477
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1135896477
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f8301030400c00c00f003303c1
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1135904477
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3200cc800cd00f340fcd0333000c1000c0000c0033003c1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc0cf30f3cc33f30c0cc00f3000f8033e03cf830f3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1135928477
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103330cc00c000c3030ccc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf03e30cc0f300cb032c3f43fdcff403e
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1135936477
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0300cc00c303000330cc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03200f8c3330f40fdcf04fc1ff070fd
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1135944477
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc3330f803200fbc3e33f43c103f40cc00c000c0307cfd
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1135976477
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300fd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087
