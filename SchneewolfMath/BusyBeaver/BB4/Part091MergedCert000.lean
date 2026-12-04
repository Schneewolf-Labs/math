import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c0M : Machine 4 := unpackMachine4 1034264637
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002003b00e03370cd0f073c13f04ccd
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 207384637
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc032003b00e03370cd0f073c13f04ccd
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1036824637
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333400ec0380cd0f073c13f070cd
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1165944637
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0103f30fc0c070f000f3c3000c0c3003c0c3c
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033030b0c200380cdc3373c1c3043c13f04ccd
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1167544637
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070fc03070c100f0c3c00c0c30f0c00fc
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c800ec038ccd3f040cdc3340f2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 795064637
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cf00203370cd000800e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 412664637
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c30e03383320f3403200380c100f033c3cc003030c033033c00cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 542744637
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f0c800e000f03203370cd00c8c32
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 543384637
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f00e000c0320334ccd00380c130f00fc03c003030c3c3000f03c1
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1181784637
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0ce00cc00e0f340c20c380c100f033c3cc003030c033033c00cd
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1181944637
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc103f03010cf003c30f0f3c33c3f3003c3c3000c0c303cc3cf0
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc333c33b30e0338033c0380c200383cd0334ccd3f3430e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1182584637
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1033433c00f0c3c3cf3f3033c3c3000c0c303cc3cf0
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccc033033b0ce30cf00e0c380f20f34fcd003b30e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1182744637
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc130340c1c304cc100f303c00c303030c0c01
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2003803303cb0f203370cdc0c8cf2
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1183544637
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13cf0c3c0cf00fcf3c3f3033c3c3000c0c303cc003c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cc0cec338c330c3800ec038fcd33343cd03cb30e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1066264637
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c103370cdf3c003c00c0c3033c00c1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f80fec3fbc023f37fcd300803e
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 9004664637
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0103f30fc0c070f000f3c3000c0c3003c0c3c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30c803ec0f80cdc3373c1c3043c13f04ccd
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 495384637
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300cccd00c803ec0340cdcf04fc100370cd
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 495864637
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070fc0c04f0130f30f000f3c3000c0c3003c00fc
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f03e00c803e300c0cdc33400dcf04fc1c034ccd
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10220824637
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0103f30fc0c070f000f3c3000c0c3003c0c3c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00fb03e30cc0cdc3373c1c3043c13f04ccd
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 187064637
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80c100c0c3000f00cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 443064637
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ff803e0f340c20f0833e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 507064637
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cf80fe0ff83c203343cd030803e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 827064637
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc03ec3340c2c308333
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1147064637
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0fe0ff803e0f340c20f0833e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 444664637
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff803e0f340f20fc833e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 510104637
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff03f3c0f3f03c3c0ff30003c00cf03ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33430cd00c3400c100f040f0d033f03f3c003f03c3c0c0f00c3c0ccf00301
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c25tll c25tlr
noncomputable def c25trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f80c3e03f080cc200f08003e03c080c0200c083fcd0f33433cd0000800c2
noncomputable def c25trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30330c00c30c30c3cc330ff8c0fe333f80f3e00cf8c33e33cf8cffe
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trl.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trr.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 511704637
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0400fc00c0400c1003c0003c000c030303c0c0303c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3000f8c03e0030c03f20033430cd003c80ff2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 572984637
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc00cf03f3c000f0000c030303c0c0f0f0
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf040cfc003043f3c000f0303c0ccf000fc
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8c03e00cf803020c33433cd0ff34003e
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c0cc30cf0c00c3333f8c3fe33ff830c3
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 573144637
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 573784637
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e0f3430200f80fe
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 573944637
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c03e03343cd0c0833e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 574744637
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030cf32c334332cccbf32
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 575384637
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0fcf03cfc0f0f0000c030303c0c00cf0
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0c0f0333c0fcf00cfc
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c32tll c32tlr
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c0cc30cf0c00c330ff8cffe0c30cc0fe00cf80f3e000f833cd0ff340332300f8ccfe
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 575544637
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e0f3433200f80fe
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 830104637
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf002300803e0304c0d00c0c3000f00cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1213144637
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3c200f80c100c0c3000f00cd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1213784637
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc33e0f343c200f80fe
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1214744637
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f340c100c0c3000f00cd
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec0fb0fe0ff80f3
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 205024637
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c03f00f000c0c30f0c003c
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e000c3020334ccd000800e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 589024637
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf00c3c0f0f0333c3ffc0003c033c0fcf03cfc0303c
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc083ccd0cf343fcd0033430cd033f000c100f040ccd
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c030303c3800030300c0f03
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 845024637
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1c3f0c3c03f00c100f00f0c3c0c3000c3030f0c303c
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc0f30c38f02303b30e0c08ccd30080cdcf04fc1c337302
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1229024637
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc00f300fcc03020033430cd00c3800c10c0f000fc003c000300c0c0f030000f003c1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 157024637
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0300c08030e0033400c100f0430cd003f0003c0c0f0f030000c03030003c00301
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 221024637
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc380c030c33403c1003340302003f0003c0c0f0f030000c03030003c000c1
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 413024637
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c383fcd033343ccd0cf340302
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 477024637
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0000400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c383fcd033343ccd0cf340302
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 541024637
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0030403c10033400fc0f0f0333c0fcf00cfc
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c3800020f33433cd0ff340302
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 605024637
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c0f0e0000c03020f33433cd0ff34030e
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 733024637
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0333c3ffc0fcf03cfc0003c3c3c03f30003c0f030000c030300ccc00cf0
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e030cc03020cf343fcd00c3800cd0c33400c1003f00cfc00f040ccd
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 797024637
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x304f301fcc07c0fc003f0c0fc0cc04303cf03c0003c003c000300c0c0f030303c3303c
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0cf3c333f0cc0c3330c3bc30e0f0cc03020c33730cdfcf0433c1ccf04f3c100334030e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 861024637
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0403c10cf07c0fc003f0c0fc00304303cf03c0003c003c000300c0c0f030303c3303c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0cf3c333f0cc0c3330c3bc30e0f0cff3020cc08f302cc337f3c10033430cd00c08030e
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1053024637
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c383fcd033343ccd0cf340302
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1117024637
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c383fcd033343ccd0cf340302
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1181024637
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c3803020f33433cd0ff3400c2
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1245024637
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0f3f03c3c00cf03f3c0fff0
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc00f300fcc0f0e0ff34030200c380c33
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 237024637
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c103f30fcc3070f000f3c3000c0c3003c0c3c
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0f833eccf8302cc08ccd03370cdc008f02
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 877024637
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc3c003cc0f3c3000c303030c00f0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf04cc1c3f00c1c307cc1
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0bccd03370cd3337c02
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0f833eccfbf3e
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 253024637
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf80cc30c33403c1003340302003f0003c0c0f0f030000c03030003c000c1
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 509024637
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34030200cf800cd0c33400c1033f0030100f0433cd
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 573024637
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0333c3cfc0fff0000f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34030200cf800cd0c33400c1003f00cfc00f0433cd
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 637024637
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0f3f03c3c00cf03f3c0fff0
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c0c0300c0c0f3e0ff34030200cf80003
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 765024637
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0fcf0fff0000f0303c003c0f0f0000c030303c0c0f3f0
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc030200cf80f3e0c33433cd0030403c1003343fcd
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 829024637
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf00c3c0f0f0333c3ffc0003c033c0fcf03cfc0303c
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33343f0d0033430cd0c0343c0d033f000c100f04330d
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc003e0cf343fcd00c080c3e
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1149024637
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0333c3cfc0fff0000f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cf30ff34030200cf800cd0c33400c1003f00cfc00f0433cd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1213024637
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cf300c0803c200cf830cd0cf3403c1033f000c1003343fcd
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1277024637
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f3e00c08033e033cc30cd0cf3403c1033f000c1003343fcd
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 384637
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33430200f003030c00c1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 77344637
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 141344637
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00040c100c0c3000f00cd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 205344637
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e03040cd00c0c3000f0002
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 269344637
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 397344637
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 461344637
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00040c100c0c3000f00cd
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 525344637
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e03040cd00c0c3000f0002
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 589344637
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 717344637
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 781344637
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c20038f02c334302cc080c2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 845344637
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c20038f023008302cc080c2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 909344637
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c2003803303040cd00c0c3000f0302
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1101344637
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1165344637
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1229344637
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000380033003cc00cd00c08003c000c030300030400c2
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 93344637
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 157344637
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00040c100c0c3000f00cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 285344637
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 413344637
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c080c200380c100c0c3000f00cd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 477344637
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc302030800e00040c100c0c3000f00cd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 797344637
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c30800e00ccf02c334302cc080c2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 925344637
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c2003803303040cd00c0c3000f0302
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1053344637
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c0c0f00c3c0f0f0fff03c3c0fcf03cfc0003c
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c3340ccd0f33403c1003f00cfc0030400cd
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3300c380f0e000cc000e00c0800c2033080c0e
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 1117344637
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 109344637
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30403c00c303030c303c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0c200f8f02c334302cc080c2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 173344637
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803e3c08302cc080c203340c1c30403c00c0c30c0070cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 237344637
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0c200f8f020c0b302030800203370cd030403030c003cc307002
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 301344637
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00f0c23c080c200f830203370cd030403030c003cc307302
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 429344637
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 493344637
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c0020c080c2030400d00c0c3000f00cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 557344637
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030c080c200f80c100c0c3000f00cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 749344637
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03040cd333403c00c0c30f0c3c3c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e030803e0cfbf3e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 813344637
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200f8f02c334302cc0bf02
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 877344637
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3000f30c1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 941344637
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0c200f8c3303040cd00c0c3000f0302
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1069344637
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cc0c200fbccd0334ccd0c0833e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1133344637
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c0c3000f00cd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 125344637
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080c200f80c100c0c3000f00cd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 445344637
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c03e0c080c20f0833e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 509344637
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc0fcf000fc0c0f0fff0000f0333c3f3c0f0f0033c0f030000c03030003c0f3f0
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c0cc300cf80cc2000f80f3e00c0833cd0ff3400cd0030403c10c33400c2
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 765344637
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3c00304003c0c0f0333c3c3c0f3f0000c030303c0c0fff0
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc033e03cf800f300c0800c20c33433cd0ff34003e
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1149344637
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc033f0333c000f0303c0fcf0fcf03cfc0f030000c030303c3c0fff0
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3033cc033e03308003e03cf83fcd00c0830cd00f0400cd0cf3400c2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 64704637
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3033430200f003030c00c1
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 128704637
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0cd000830200040c100c0c3000f000d
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 195904637
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200380c100c0c3000f00cd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 199104637
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30334302003800100c0c3000f00c1
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 202304637
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800303040cd00c0c3000f0002
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 205504637
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800303040cd00c0c3000f0002
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 211904637
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200380c100c0c3000f00cd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 215104637
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30334302003800100c0c3000f00c1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 218304637
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800303040cd00c0c3000f0002
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 221504637
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c302003800303040cd00c0c3000f0002
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 227904637
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 231104637
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030403c00c303030c303c
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c03e030f30203370cd0c08f02
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 234304637
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030c03e0c0b3023c08003
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 237504637
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3000f30c1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc03030c03e0c0b3023c08003
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 243904637
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cf3e0c0803e0cfbf3e
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 247104637
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 253504637
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30200f80c100c0c3000f00cd
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1536704637
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c302030c0c100c0c3000f00cd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2816704637
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0334302030c00100c0c3000f00c1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 4096704637
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c302000c0c303040cd00c0c3000f0002
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 7936704637
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c302030c0c100c0c3000f00cd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 9216704637
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0334302030c00100c0c3000f00c1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 14336704637
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc302030c0c100c0c3000f00cd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 15616704637
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030403c00c303030c303c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f30203370cd0c08f02
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 16896704637
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30c003cc08f02c00cc0203370cd030403030c003cc304302
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 22016704637
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc302030c0c100c0c3000f00cd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 384704637
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c30f340c1033430200f0cf03fc033000c0c303cc033c
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 477504637
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc033303ccc03f30030c03c30000c030303c0c0fc30
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0f3f03c3c00cf03f3c0fff0
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0030403c10033400010fcf000fc033f00301
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc303c380c030030c03020f33433cd0ff34030e
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 509504637
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30330c033e0ff34030203cf800cd0c33400c1033f0030100f0433cd
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 733504637
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0333c3cfc0fff0000f03f303c3c0f030000c030300ccc0fcf0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0cf300c380f0e030cc33cd0ff3430cd0030400cd033340302
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 765504637
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0003c0c0f0333c3c3c0f3f0000c030303c0c0fff0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc3fcd0033430cd0cf340302
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 778304637
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340c1c304cc100f303c00c303030c0c01
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf00e00cc0f3cc08f02c3340020c0800e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 797504637
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0334cc103070c1f30703c3004c3000c303000f3c01
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0ccc33f0cc00ec038f020c0b302fc08033
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 810304637
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340c1c304cc100f303c00c303030c0c01
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03ec0cc0f3cc08f02c334c020c0803e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 829504637
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3033430200f80c100c0c3000f0c0d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 835904637
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc0e03cf302c3343023c08cc103070c100f0030c0c0c30c0f00cd
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 839104637
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c08302cc08c0e03340c1c30403c00c0c30c0070cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 842304637
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340c100c0c3000f30c1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 845504637
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc08c0ec3370c1033403c00c0c300304c02
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 851904637
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c0c3000f00cd
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 855104637
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d03370cd03070c100c0c3000f000d
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 858304637
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd000b00203070c100c0c3000f00cd
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c151M : Machine 4 := unpackMachine4 867904637
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10337cfc00f3c3cfff3cf03fc3c3000c0c3033c3ff0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff830230f8fcdf3343cdff3433e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 871104637
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc08c3e03cf30203370cd0c08f02
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 874304637
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080cdc3340c100c0c3000f30c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 877504637
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd30080c100c0c3000f30c1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 883904637
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03ccf3e0c08c3e0cfbf3e
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 887104637
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c0c3000f00cd
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 2176704637
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cf302c3343023c08cc103070c100f0030c0c0c30c0f00cd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 3456704637
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc0f3c08302cc080f303340c1c30403c00c0c30c0070cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 4736704637
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cdc0080c100c0c3000f30c1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc333c0bf0200cfc33
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 8576704637
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30203cc0c100c0c3000f00cd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 9856704637
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc330c08033f0cc00d033403c00c0c300304002
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 16256704637
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc080f3c3cf30203370cd0c08f02
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 17536704637
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cdf0080c100c0c3000f30c1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 22656704637
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0c100c0c3000f00cd
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1117504637
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff03c3c0fcf03cfc0003c
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd0c33400c10fcf000fc033f003c1
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0c33003cc030e0cf343fcd00c080f0e
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1149504637
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf000fc000f0303c0ccf0fcf03cfc0f030000c030303c3c0fff0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033cc030200cf80f3e0c33433cd0030403c1003343fcd
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 2432704637
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c203cc0c100c0c3000f00cd
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 3712704637
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc00f0f08302030803303340c1003403c00c0c300004002
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 8832704637
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3c203343cd0c080f3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1024637
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0c0833c03040cd33c0ff000c0c303cc003c
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1184637
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd0c080c10cf00010334cf03fc033000c0c303cc003c
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 65504637
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302000c0cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 132704637
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0300c08030e0033400c100f0430cd003f0003c0c0f0f030000c03030003c00301
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 135904637
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0300c08030e0033400c100f0430cd003f0003c0c0f0f030000c03030003c00301
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 139104637
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc04303c003f000f0000c030303c0c0003c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c030e0300c030200f0400cd0c33400c2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 142304637
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30400fc000040301003c0003c000c030303c0c0303c
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc300c3800030300c00020003400cd0c3340302
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 148704637
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c3fc3ff000f3c3c
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0c040c10f07ffcf3f03fc3ff0001
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc3bfcdf3343cd3f34302
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 151904637
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f37c0d0334ccd0f0400d00043010304c0d
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30e3c3bf0e0038c0eff340020c0bc0e
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 155104637
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf0f033cffc003c30f0f3c
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0c040c13ff3ffc00043c1
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30e3c3bf0e0038c0eff340020c0bc0e
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 158304637
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0300c08030e0033400c100f0430cd003f0003c0c0f0f030000c03030003c00301
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 164704637
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c3fc3ff000f3c3c
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0c040c10f07ffcf3f03fc3ff0001
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf8f3efcfbfcdf3343cd3f34302
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 180704637
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c3fc3ff000f3c3c
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0c040c10f07ffcf3f03fc3ff0001
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf8f3efcfbfcdf3343cd3f34302
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 183904637
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c3fc3ff000f3c3c
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0c040c10f07ffcf3f03fc3ff0001
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf8f3efcfbfcdf3343cd3f34302
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 187104637
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30203083cd3f37fcd0334ccd0c040c10f07ccd
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1537504637
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0300c0c00c30030400cd000c03030000f00302
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 2817504637
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30003c03020300c03030000400c1000c03030000f000cd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 4097504637
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f0000c0c0300c0c00cd00008003c000c03030003040302
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 7937504637
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c30c080030c0c3c3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 9217504637
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30003c03020300c03030000400c1000c03030000f000cd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 14337504637
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c30030400cd000c03030000f00302
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 16897504637
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc03020300c03030030400cd000c03030000f03002
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 22017504637
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c30030400cd000c03030000f00302
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 385504637
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0800303040cd0f34ff000f0f3000c0c3033c033c
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 449504637
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc08003033400103043cd00f0cf03fc033000c0c303cc033c
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 772704637
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300fc000f0303ccc0f300f0303c0f030000c03030003c3c0f0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c1f0f0700c100f0703c13cc07f301f03f03301ccc0400c1
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc302f0c0b30cd00c0b03020033700cdccf04f3c1fcf0430cd
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33ff0cfcc330f0cf3c33030cf0c33c0c38c30ef0c38cc33
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 775904637
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fc000f3303c303f0c0f0000c030303c0c3c0f0
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c10cf0733c13cf0400c1ccc04f301fcc0700c1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030e30c0bc30200c380302c033430cdcc3370302
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc330f0cf3c333f0cccc33f0c380c33c30cfcc33
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 788704637
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9c31d1bf00264000d77009931d15dc0012363a3213258d8e5c44c97b639710004ed8e8c892d601b36e1325800058c0270000eec24b58000180000000006000458000180000800016324b5b36cdb8
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd944830264cdb1cb80004786483000001b2848004ba379610000e8f0c08099006c72e001201b31453258d9b62d4c97b66d8b4002000362d0012e8f306400031d1e254c96000d8b40048077961
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d1e6d9b1b36c7476c70d8e66d801b00018000), (unpackWindows 5 3 5 0x1324c9600240020000), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 798304637
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30433c13cc07c0fc0cc07f301cc0f3c0f0000f0f030000c03030303c0c0fc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0cffc330f0cfc30e030cf3c3300c3b30cd00c0800cd3cf07f3c10c334c30e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 820704637
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28de8079cb85afa3ce72e009d0003cb85afa000f2e16be8079cb800080001631345800058c000000006000458000180a2d6000060009a65d16ac
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x48dd19d000139746741346e72eec44d163745731345e5d15cca2d63cbbb113468f2eec45afb9ce72e28dee739cb8a2d601bbb128b5e72eec4
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2808521923768) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c679a69a2d601e5dd5345800372d001201bb5640048079a69001319fb4640003a33f250268e8cd79009d3a33cf80000000c804002000372d
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4fc64830000375920d3458f2e8ae4d179cba2b809a672e8b6000119f8c08000006eb124d1a3ce5dd68b5e7397754d1b9ce5dd409a006e8ae
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2797516068725) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339074020) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8cfd9ce479c8079746797446e8e72e1e5c01b80018000), (unpackWindows 7 3 5 0x4d1346a68ba2d600240020000), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2808521923768) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2797516068725) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339074020) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 2113504637
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0200ccc0203343cd0c0833c3fc003c3cc003030c033033c00c1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 8513504637
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0803330080cd0f343020cf0ff000f0f3000c0c3033c00c1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 9793504637
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0200ccc0203040cd0f34302
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 22593504637
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0803330080cd0f343020cf0ff000f0f3000c0c3033c00c1
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 3457504637
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03340302c0307c0c100337003cf00043030000c30030000f000c1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff00fccccff3333c3ccfc33ff0cf0c33f0c080c33f30cc3333
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 4737504637
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc03c0c333c0cff0330cccc00cdf0008003c000c03030003040302
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 17537504637
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f030cc33333c3cc00cdfc008003c000c03030003040302
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1028704637
noncomputable def c207tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2944800048c00080001232894800048c4d12000123289480001800000000060004480001804a52000060000029c7180
noncomputable def c207tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d1801c62a294600038a8251801c62a094600038a80112353ae7289480038a8a258000e2a134600038a8
noncomputable def c207tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 580678796) c207tlll c207tllr
noncomputable def c207tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x252801c531134a00034c4a528000d31289a00034c40118354e2a089b806a9b8a512000d31094a00034c4
noncomputable def c207tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2512000d4940020003525a252000d4940000003201a52801c531004a0d534c4251201a933000038e3201
noncomputable def c207tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325534745796) c207tlrl c207tlrr
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836289493160) c207tll c207tlr
noncomputable def c207trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12801c68c53448071a31a51201c68c69448071525a512000d49494480715254d1201c54949448071a31
noncomputable def c207trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa52838c68c494a0e31a314d2838c68c404a0e31a31252801c68c534a0071a31a52801c68c689a0e31a31
noncomputable def c207trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2790118595121) c207trll c207trlr
noncomputable def c207trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x252801a989804a006a626a26801a9899344806a6260112354d574000006a712251201a989a944806a626
noncomputable def c207trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3538e0e94a0e2a6260008a9a989894a0e2a626a52801a989804a0e2a626a26838a989934a0e2a626
noncomputable def c207trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325534717478) c207trrl c207trrr
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581376561) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324057900325) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x354c0388d4e00d4a71c0018000), (unpackWindows 12 3 5 0xa5289a5094a513401294a253449289a25202240020000), c207t⟩
theorem c207tlll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlll.values = true := by
  decide +kernel
theorem c207tllr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tllr.values = true := by
  decide +kernel
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 580678796) c207tlll c207tllr (by decide +kernel) c207tlll_closed c207tllr_closed
theorem c207tlrl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlrl.values = true := by
  decide +kernel
theorem c207tlrr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlrr.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325534745796) c207tlrl c207tlrr (by decide +kernel) c207tlrl_closed c207tlrr_closed
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836289493160) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trll.values = true := by
  decide +kernel
theorem c207trlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trlr.values = true := by
  decide +kernel
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2790118595121) c207trll c207trlr (by decide +kernel) c207trll_closed c207trlr_closed
theorem c207trrl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trrl.values = true := by
  decide +kernel
theorem c207trrr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trrr.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325534717478) c207trrl c207trrr (by decide +kernel) c207trrl_closed c207trrr_closed
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581376561) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324057900325) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1031904637
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x194480039a80000a865e400448d50d9c01133543670002000048c0000000060004480001800000a81c6000022a0748c
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8ca4e6a4dc227739aaf008ca006a4dc232839a937089d806abc0651239ce6a1944ce739a80008a8652f089d8e6abc0
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736375220648) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x460d57a29232801cd4948ca0e73525232939cd494000432f2010113354379000000032010001038c8040020003525
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x935432cc0464e6a85200003540e0c0022aea6260112355d5b4044cd5756d000001aa0480460e6a852
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18871581225) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18401791460) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x150ccd571aaf39cc73980739aa035427350e6a00d4a81c0018000), (unpackWindows 5 3 5 0x1194011802240020000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736375220648) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18871581225) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18401791460) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1035104637
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308fcdff343023337ccd03043c103343cd
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3300cc3333cccf0e0f0b3c20c3bf0e
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1038304637
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcff0e0c0830e3c38033
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1044704637
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc383020f34fcdff3430e
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1047904637
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0034c0d00040c10f07c0d
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0e0038c0eff340020c0bc0e
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1051104637
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c38f0efc38c0e0008302003bc0e
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1054304637
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f0003c0f0f03f3c0fff0
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c214tll c214tlr
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e03c383fcd0f33433cd00c0830cd00f0400cd033f0333c0fcf000fc003040ccd
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1060704637
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcf83020f34fcdff3433e
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1070304637
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0c0833e3cf8033
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1076704637
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcf83020f34fcdff3433e
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1079904637
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcf83020f34fcdff3433e
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1083104637
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bfcd0c080c2f3343cd0f040cd3334fcd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1089504637
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0803303040cd0f34ff000f0f3000c0c3033c033c
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1984637
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc80cdc33733233040c1c30403c00c0c30c0f3cc1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 78944637
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 142944637
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2f03bf32ccc8f3233cb0cdc3040cd000403030c003c0304332
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 206944637
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cd00c80c100c0c3000f30c1
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 270944637
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000ccf23ccbf32f3c833203370cd030403030c003cc307332
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 462944637
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccf2f3cbc0eccc8f3203370cd0ccbf32
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 526944637
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00fc320cc8cf203040cd00c0c3000f0c32
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 718944637
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3370c1033403c00c0c300304332
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 782944637
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c0c01
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32c334332cccbf32
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 846944637
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3340c100c0c3000f30c1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 910944637
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80cdc3340c100c0c3000f30c1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf23ccbf3233cbc0e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1102944637
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f30703c00c0c3000f00c1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1166944637
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc0e03040cd00c0c3000f0332
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1310944637
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c13307cc100f303c00c303030c00c1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc0e303ff320ccb3323cc8cf2
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 2590944637
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3000f00c1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303ccf2ccc8f32fccbcf2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 7710944637
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc8cf2f0380c100c0c3000f00cd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 8990944637
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c038300f00cc8f032fc0c830f2000c8000d00334003c000c03030003043032
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 15390944637
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcf2f038c3f3ccbf32c334332ccc8cf2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 21790944637
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc8cf2f0380c100c0c3000f00cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 110944637
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f0f8f32c334332cccbf32
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 174944637
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2f0fbf32ccc8f3233cb0cdc3040cdc00403030c003c0304332
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 238944637
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c3000f30c1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 302944637
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80cdc3340c100c0c3000f30c1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf23ccbf3233cbc3e
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 494944637
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323037c0d03340c100c0c3000f000d
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03ef0c833233c8c3e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 558944637
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf230fbc3e03040cd00c0c3000f0332
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 750944637
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03040cd333403c00c0c30f0c3c3c
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e33cbc3e0cfbf3e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 814944637
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32c334332cccbf32
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 878944637
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e03040cd00c0c3000f3c32
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 942944637
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f80c100c0c3000f00cd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1070944637
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffc00f3c3c00c0c30f0c0cfc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcfbc3333cbc3e3337ccd0cc833e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1342944637
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033703c00c0c3000f00c1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333ccf2ccc8f32fccbcf2
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 7742944637
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433c0304ff000c0c3033c003c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e0cc8cf23fcbcfe
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 20542944637
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33cfccf0f03cfffc0003cfc0f3fcf000fc3f030000c03030fc3c3f3f0
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff03cfc3f3f0f0fcffcf030fcfc3f3fcfc
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c3c8ffcd3cf37f3cdfff3400cd3c33400c13fff3fffc03f07f0cd
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcff0c3fc0cff0f3fc3f3e3fcf8f33e3c0f8333efccfbff3e
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 21822944637
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8ff2f0fbffe0cc80cd0f3403c00c0c300304cf2
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 66304637
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33cc8332cccbf3203340c1c30403c00c0c30c0f30cd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 130304637
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc30700d033700100c0c3000f00c1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf32f0c8332cccbf32
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 197504637
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccb00ec3370c1033403c00c0c300304332
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 200704637
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c038cc33cc8332cccbf3203340c1c30403c00c0c3000070cd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 203904637
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3000f30c1
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330ff320ccb3323ccb00e
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 207104637
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000f30c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330f00eccc8f32fcc8003
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 213504637
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3000f00cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 216704637
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fccb00e330f33203370cd0cc8f32
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 219904637
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c3000f30c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330ff320ccb3323ccb00e
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 223104637
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3000f30c1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f00eccc8f32fcc8c03
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 229504637
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccb03ec3370c1033403c00c0c300304332
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 232704637
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fccb03e330f33203370cd0cc8f32
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 235904637
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c3000f30c1
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f03eccc8f32fcc8c03
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 239104637
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330ff32ccc8f32c0fb03203370cd030403030c003cc304332
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 245504637
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3f8332c0fb3fe033403c0304cf000c0c303fc03cd
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 248704637
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330cf32c334332cccbf32
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 255104637
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0f80c100c0c3000f00cd
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1538304637
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00ffccb3323cc8cc3c3370c1033403c00c0c300304332
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2818304637
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f330fcc33cc8332cccbf3203340c1c30403c00c0c3000070cd
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 4098304637
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd00c80c100c0c3000f30c1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3f30f0033ccbf32000cc03
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 7938304637
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c332330c0c100c0c3000f00cd
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 9218304637
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ffcc8cc3f30f33203370cd0cc8f32
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14338304637
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03ffccb3323cc8cc3c3370c1033403c00c0c300304332
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15618304637
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcc8cc3f30f33203370cd0cc8f32
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 16898304637
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203370cd30c80c100c0c3000f30c1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033ccbf32000fc03
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 20738304637
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c332330f03f033403c0304cf000c0c303fc03cd
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 22018304637
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30cf32c334332cccbf32
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 3138304637
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c332330c0c100c0c3000f00cd
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 4418304637
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0cd00cb03203070c100c0c3000f00cd
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f3c3f00f303c30f330fcc303cb0f2300c00f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 8258304637
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30f0cc80cd0f34cc30cf0ff000f0f3000c0c3033c00c1
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c285M : Machine 4 := unpackMachine4 9538304637
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc33f0c3cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15938304637
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0f00c100c0c3000f30c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc3ccc8f32fccbcc3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 17218304637
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfccc333cbc0330fc0cdf0c803c00c0c300304332
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 22338304637
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0cc80cd0f34cc30cf0ff000f0f3000c0c3033c00c1
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 779904637
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c303030c3c01
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f32c3370320ccbf32
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 811904637
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c303030c3c01
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3ef0fbc33ccc8f32c337c320ccbf32
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 837504637
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33ccf32c334332cccbf32
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 840704637
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f038cf33cc8332cccbf3203340c1c30403c00c0c30c0070cd
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 843904637
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203370cdc0c80c100c0c3000f30c1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0eccc8f32fcc8c33
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 847104637
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203370cd30c80c100c0c3000f30c1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0eccc8f32fccb033
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 853504637
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c3cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fc3bcceff38332f0383cd0334ccd3f3430e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 856704637
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cc0cd0cc800e00040c100c0c3000f0c0d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 859904637
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f03800e3038c33f0c80cd00c803c00c0c300304332
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 869504637
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10337cfc00f3c3cfff3cf03fc3c3000c0c3033c3ff0
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8332f0f8fcdf3343cdff3433e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 872704637
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccbc3e33cf33203370cd0cc8f32
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 875904637
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3303040cd00c0c3000f3c32
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 879104637
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3303040cd00c0c3000f3c32
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 885504637
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33ccf3e0ccbc3e0cfbf3e
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 888704637
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433c03040cd33c0ff000c0c303cc003c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc33e3f34332f0fbf3e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 2178304637
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf32c334332cccbf32
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3458304637
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33cc8332cccbf3203340c1c30403c00c0c30c0070cd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 4738304637
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3000f30c1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc33ccc8f32fccbc33
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 16258304637
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcc8cf3f3cf33203370cd0cc8f32
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 17538304637
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc332f0cccf303040cd00c0c3000f3c32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1163904637
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300380ce0f380cd00c803c00c0c300304332
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1195904637
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfcfef0f8cfe0ff80cdf0c803c00c0c300304332
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 8898304637
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff30f340c1033433200f0cf03fc033000c0c303cc033c
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 591424637
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c030f03c3c0ccf0003c3f3c0f3f03ffc0303c
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c312tll c312tlr
noncomputable def c312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83ccd0cf343fcd0033430cd033f000c100f040ccd
noncomputable def c312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c030303c3800030300c0f03
noncomputable def c312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c312trl c312trr
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312trl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trl.values = true := by
  decide +kernel
theorem c312trr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trr.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c312trl c312trr (by decide +kernel) c312trl_closed c312trr_closed
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1231424637
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f0003c0c0f0333c3c3c00cf0000c030303c0c0fcf0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0f0e003cc0cf30cf34033200f0400cd0c334030e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 95424637
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00c3c0f0f0033c00330000c030303c0c00f30
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0303c00cf0fff00cfc0f3f00ffc0003c
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c10033400c10fcf000fc033f00cc1
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c3803320cf340fcd0ff340f32
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 223424637
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c0300cc80f3200c3830cd0cf3403c1033f000c1003343fcd
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 415424637
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c316tll c316tlr
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c030e03c383fcd0f33433cd00cc830cd00f0400cd033f0333c0fcf000fc003040ccd
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 479424637
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f040cfc0ccf03f3c003f00001
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c383fcd033343ccd0cf340332
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 543424637
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c3800320f33433cd0ff340332
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 607424637
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c0f0e0000c03320f33433cd0ff34030e
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 735424637
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c0ccf0fff03f3c0f3f0000f03f303c3c0f030000c030300ccc00cf0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e030cc03320cf343fcd00c3800cd0c33400c1003f00cfc00f040ccd
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 863424637
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003f0303c3ffc0003c0ccf00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c330ccc83f3200c3833cd0ff3400cd0030403c10c3340332
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1055424637
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c383fcd033343ccd0cf340332
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1119424637
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c323tll c323tlr
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e03c383fcd0f33433cd00cc830cd00f0400cd033f0333c0fcf000fc003040ccd
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1247424637
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff0033c0fcf03cfc0003c
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc00f300fcc0f0e0ff34033200c380c33
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 127424637
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0303c00cf0fff03cfc03ff0000f0fcf0033c03cf00c3c000300c0c0f0303c3c033f0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c033e03cf8033203f343fcd03cc803cd0033430cd003043f3c003f00cfc00f0433cd
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 191424637
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0f3f03c3c00cf03f3c0fff0
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00c340f0d0033400c10fcf000fc033f003c1
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033e03cf80c320f33433cd0ff340332
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 255424637
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e0330c3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 447424637
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0f0f0033c00330000c030303c0c030f0
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0303c00cf0fff00cfc0f3f00ffc0003c
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c10033400c10fcf000fc033f00cc1
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033e03cf803320cf340fcd0ff340f32
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 511424637
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34033200cf800cd0c33400c1033f0030100f0433cd
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 575424637
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e0330c3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 639424637
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff0033c0fcf03cfc0003c
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c0c0300c0c0f3e0ff34033200cf80003
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 767424637
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e033cc3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 831424637
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c030f03c3c0ccf0003c3f3c0f3f03ffc0303c
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33343f0d0033430cd0c0343c0d033f000c100f04330d
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc003e0cf343fcd00cc80c3e
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 1151424637
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e033cc3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1279424637
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003f0303c3ffc0003c0ccf00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff300cf80f3e033cc33cd0ff3400cd0030403c10c3340332
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2784637
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc833c03040cd33c0ff000c0c303cc003c
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 67104637
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80c303040cd0f34ff000f0f3000c0c3033c033c
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 198304637
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc380cc30c33403c1003340332003f0003c0c0f0f030000c03030003c000c1
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 201504637
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033200c3800c1000c03030000f000cd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 207904637
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc300038030e0000c00cd000c8003c000c03030003040332
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 214304637
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380c30cc80cd0f3400e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 217504637
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c383cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 230304637
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 239904637
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c30330f3003300f8033e0c30c00cd300c8003c000c03030003040332
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 246304637
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340c10ff0ffcfff03c1
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf803e3f37fcd0cc833e
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 249504637
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 2819104637
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03320330c00c1000c03030000f000cd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 7939104637
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9219104637
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c3cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 14339104637
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 22019104637
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 387104637
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332030c0cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 454304637
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d6600039a8b598000e6a2c9600039a8b59200012300020d51c984d98000e6a0002000048cb25200012312948000180000000006000448000180b2520000601364800048c
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa8988040002a3971103ac01cd3300070d514e40000000c80536b00034cc75ac000d331d6480034cc039801ce6a00e4806aac4b26c000d332d6b00034cc
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965618641320) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75ac01cecc6d6b0073b31b26c01cecc40eb0073b314dac01cecc53648073b31759201cecc5d648003525b252000d4953648003525b592000d496d648073b31
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c39a98980000d513034dac01a9899d6b006a626b5ac01a989ad64806a626b26c01a9899364806a626039201cd554000006a892759201a98980eb006a626
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894202161) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536884517) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 13 3 5 0x5ad675ac9b580eb5936001d6b25d64a6c9039364a40020000), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965618641320) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894202161) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536884517) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 457504637
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c3547781cc70d51de0639201aaf11c9b80039a8039201aaf11cca00034cca3280001230002000048c651200012328948000180000000006000448000180651200006000020d51d98
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe60073a29639801ce8a68ca00035256512000d495cca00035256518000e8a40002a262010000a8edc468c70d514ec001c35453b1cc70d514ec0000000c8040020003525
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2802211692000) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18e4807355d000001aa2499462a387510398a8e1d458e62a38751039201cd5740e62a3b7396398a8edce59462a387390398a8e1ce58e62a387390000a8edce59462a3b739
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cca0d51c33a32835470cdcc70d51c3300003544c0c0070d51c33a31c35470cc0e6006a8d2639801aa349cc70e6a626a32801a98980070e6a626a31c39a9899946006a8d2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978369746470) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44271417) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 13 3 5 0x519473294639cc7000e6518c7300e63289639207240020000), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2802211692000) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978369746470) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44271417) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 460704637
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f0ff0f3c03f0ffc3f3003c3c3000c0c303cc0cf0
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c10c343013ff3ffc0304cfcf3f3f3c0cf0f3c03f03fc
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c833200cb032ccc83cd3f34ccdfc340cdf337fcd
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0fcc3030ccc30f0c30e3c38c0ecfc800ef03bf0e
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 463904637
noncomputable def c356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x726e000e6a12e4800048c739200012300020d51d9872520000600002000048c0000000060004480001804a520000601c94800048c
noncomputable def c356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39c000d3b12ec0073dd073b001cf741c9700034ec4bb0000f741cec0003dd07392000d331c9c0003dd003b0000f7400ec0073dd0
noncomputable def c356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337938884) c356tlll c356tllr
noncomputable def c356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7252000d4940002a262010000a8edc4400200035254b9c01cd3b1ce700734ec739c000d3b00070d514ec039c01cd3b00000003201
noncomputable def c356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739c01d30c5c970074c31039c01d30c52e70074c314b9201d30c5ce48074c314b92000d495ce48003525039201d30c40070074c31
noncomputable def c356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337515301) c356tlrl c356tlrr
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298959185132) c356tll c356tlr
noncomputable def c356trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739201edd85ce4807355d039201edd852e4807b761739c39d30c40e4807355d725c39d30c40e70e74c314b9c39d30c52e4807355d
noncomputable def c356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aa2480e70e7b7614b9c39edd85ce70e7b761739c01edd840070e7b761725c01edd840e7007b7614b9c01edd85c970e7b761
noncomputable def c356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879553889) c356trll c356trlr
noncomputable def c356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39c39a9899ce7006a626001c39a9899c970e6a626725c01a98980e7006a6264b9201a9899ce4806a626001c01a98992e7006a626
noncomputable def c356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce60073a2b7398000e8ac0e60073a2b4b9801ce8ac0e60003a2b739c39a98980000d513037258000e8ad2e60003a2b
noncomputable def c356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298974287398) c356trrl c356trrr
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337937446) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894206513) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 11 3 5 0xe7392e701ce725c0039ce4a5c90392e4a40020000), c356t⟩
theorem c356tlll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlll.values = true := by
  decide +kernel
theorem c356tllr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tllr.values = true := by
  decide +kernel
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337938884) c356tlll c356tllr (by decide +kernel) c356tlll_closed c356tllr_closed
theorem c356tlrl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlrl.values = true := by
  decide +kernel
theorem c356tlrr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlrr.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337515301) c356tlrl c356tlrr (by decide +kernel) c356tlrl_closed c356tlrr_closed
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298959185132) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trll.values = true := by
  decide +kernel
theorem c356trlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trlr.values = true := by
  decide +kernel
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879553889) c356trll c356trlr (by decide +kernel) c356trll_closed c356trlr_closed
theorem c356trrl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trrl.values = true := by
  decide +kernel
theorem c356trrr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trrr.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298974287398) c356trrl c356trrr (by decide +kernel) c356trrl_closed c356trrr_closed
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337937446) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894206513) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 470304637
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc383320f34fcdff3430e
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 473504637
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f37c0d0334ccd0f0400d00043010304c0d
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30e3c3bf0e0038c0eff340320ccbc0e
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 476704637
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd03043c13ff3ffc0c040cd
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38f0efc38c0e00c8332003bc0e
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 479904637
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3ffc0003c0c0f0fcf0003c0f0f0033c0f3f0
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00c0400c100f040cfc0ccf03f3c003f00001
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300c380f0e0300c3fcd033343ccd0cf340332
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 486304637
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 495904637
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f0ff0f3c03f0ffc3f3003c3c3000c0c303cc0cf0
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100343013ff3ffc0304cfcf3f3f3c0cf0f3c03f03fc
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33200fbfcd0f34fcd00c80cd3334f0df03430dfc37ccd
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc3fc0c0c3f30cc03f00cf3ef0f833efcf8f03
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 502304637
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 505504637
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 508704637
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8fcdff343323337ccd03043c103343cd
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 511904637
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34033200cf800cd0c33400c1033f0030100f0433cd
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c367M : Machine 4 := unpackMachine4 710304637
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f0303ccc0f0c3f000fc303f0000f0f0f0c03c0c0f0fc0c000300c0c0f030003c3f0f0
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c100f0703c10030703fc30ff300c1cc3f0c0fc0c3f000fccccf0f33cc03f003fc
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc8f3cd00cc833cdcc334f0cdccf3700cdcff0400cd33f0733c103f070fc10ff0430cd
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3333cc3cf3033cc3f0ecfc3b0cf3c3c3b330e03c38c30e00c3b030e0cc38cf0e
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 713504637
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0303c0ccf0f0f0000c030303c0c0003c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc030e03c3833cd00f0400cd0c3340332
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 716704637
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0f3c30f3c3c0cf3f3c
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2ff3433203c83cd0334ccdf334fcd
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcff0ecfc830e3c380f3
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 719904637
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3333c0c0f3303c3c0f0f0f0fc3c0f030000c03030fc0c0003c
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf3430cdcc334f0cdc030400cd0c3f330fc0030700cd
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c383f0eccc380f0ec3c3b030e30c38c33200ccb033200c38330e
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fcc3cf3cf3cc03f3033cf0cf3003cf00f3303ccccf3
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 726304637
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcd0cc830e0334ccd0cf0f3c03043cd
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 729504637
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e03cc3cd3f3433203040cd0cf0f3c0004ccd
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 732704637
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320cc830e33343cd3cf00c10334fcd
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 735904637
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3320c3803333343cd3cf00c10334fcd
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 742304637
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcd0cc833e0334ccd0cf0f3c03043cd
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 751904637
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0f3cfcf3c3c00f0c3c0cf0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33cfbf3e33cc3323f37fcdf3340c10334ccd0f3433e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 758304637
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf83320f34fcdff3433e
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 761504637
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcd0cc833e0334ccd0cf0f3c03043cd
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 764704637
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3f3cf0f033c3cf0cfc
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc80f20fc8fcd3337ccd0f37fcd
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe03cfcfefcf80fe33f83fe
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 767904637
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcd0cc833e0334ccd0cf0f3c03043cd
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 774304637
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33200380cd3034f0d0f3433c3fc003c3cc003030c033033c00c1
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 777504637
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc04303c003f000f0000c030303c0c0003c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0c0e00c3830cd00f04330d003340332
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 790304637
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc800e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 793504637
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33200380cd0304c0d3c343cd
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
noncomputable def c385M : Machine 4 := unpackMachine4 822304637
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c340cd33343c13ff3ffc0304c0d
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf803e3f37fcd0cc833e
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 825504637
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc803e0334c0d3c343cd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 838304637
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300fc000f0303ccc0f300f0303c0f030000c03030003c3c0f0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c3c10cf0733c100f0703c1f03f000c1c0304c3c1
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ef0c3bc33200c3b030e00ccb0332c033430cdcc334c332
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cfccf30f3cf3cf3033cf0cf3ccc38f30efcc38ccf3
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 841504637
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccb00cdf030400cd00cc800c1c0304003c000c03030c00f0c0c1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccf30e0cc3b330efcc38ccf3
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 870304637
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e0f34fcd03040cd3334332
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 886304637
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340c10ff0ffcfff03c1
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf8c3e3f37fcd0cc833e
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3459104637
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccb00cdf030400cd00cc800c1c0304003c000c03030c00f0c0c1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30fff3cc330fccc3c3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1030304637
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229e748c0112353ee72894800048c4d120001232944800048ca252000060000029e71800000000060004480001804a520000600002000048c
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x226801c531289a00034c44d28000d31294a00034c4225801c62a089b806a9bc4d18000e2a294600038a84de6000e2a134480034c4
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2789044402344) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x134a0071a31a52801c68c69448071a31226801c68c689a0071a314d12000d49694480035250000f38c8040020003525a252000d4953448071a31
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x353ce0d34a006a626a52801a98980448e2a65ea51201a989889a006a626226e01c5534000006a7924d1201a989a89a006a626
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18402712113) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x388d4f00d4a79c0018000), (unpackWindows 11 3 5 0x44de94a2694a26844d2944a689a25202240020000), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2789044402344) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18402712113) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1033504637
noncomputable def c393tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c9f569089d327d5a4b3ac0001230002326748c0112364fe70000326718000080001232c94800018000000000600044800018075920000601d64800048c
noncomputable def c393tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ff2000eac089d327d4c4d2f4c9f56b1d6d327d5ac4ff2000eac089d327d5acd274c9f56b1d6d327d5a422f4c9f56934bd327d5a40008c9f56b08bd327d5ac
noncomputable def c393tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3615610099108) c393tlll c393tllr
noncomputable def c393tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd25cc9f63608b7327d8d84bac000d3516eb00034d4225cc9f636349f806cccc22fe01b3331d6d327d4c422f4c9f53134bd327d4c4227e01b33334bf806cccc
noncomputable def c393tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8000d895d648003625b696364ffd000000032010001338c8040458d93ff44e96364ffd17a48d93ff4759cc9f63613a48d93ff4b692364ffd17a58d93ff4
noncomputable def c393tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3622589421784) c393tlrl c393tlrr
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3615610098884) c393tll c393tlr
noncomputable def c393trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6933ec74e4045cfb1d3901133ec74e53a4cfb1d395e933ec74e74970075b3122dc01d6cc5d670003b315bac000d896ceb0003625225c01d6cc74b70075b31
noncomputable def c393trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4bac01b1c996eb006c72622fe01d59974bf8075665000001b264aceb4fb1d39227e01d59952eb4fb1d395e973ec74e6da5cfb1d395bad3ec74e749f8075665
noncomputable def c393trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1350179691833) c393trll c393trlr
noncomputable def c393trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e963ab1df97a58eac77e5e923ab1dfada48eac77e01163ab1df9d67006c9da01123ab1df88b7006c9da225c01b276b497006c9dad2dc01b27693a48eac77e
noncomputable def c393trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5bac364faeeceb0d93ebb5e96364faeeda58d93ebb4bac364faeeda48d93ebb0116364faed3a48d93ebb0000364ce0c0448d93ebb5e92364faed3a58d93ebb
noncomputable def c393trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3136817907582) c393trrl c393trrr
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086739752742) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1300032927269) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xc9f403a8d9300d8c99c0018000), (unpackWindows 28 3 5 0xd2fe45ff49f913f75b5a5e88bd693a227567596eb25d6759da5b88b7692e225d6d2d7a5a74b01176d257a4a749759202240020000), c393t⟩
theorem c393tlll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlll.values = true := by
  decide +kernel
theorem c393tllr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tllr.values = true := by
  decide +kernel
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3615610099108) c393tlll c393tllr (by decide +kernel) c393tlll_closed c393tllr_closed
theorem c393tlrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrl.values = true := by
  decide +kernel
theorem c393tlrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrr.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3622589421784) c393tlrl c393tlrr (by decide +kernel) c393tlrl_closed c393tlrr_closed
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3615610098884) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trll.values = true := by
  decide +kernel
theorem c393trlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trlr.values = true := by
  decide +kernel
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1350179691833) c393trll c393trlr (by decide +kernel) c393trll_closed c393trlr_closed
theorem c393trrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrl.values = true := by
  decide +kernel
theorem c393trrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrr.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3136817907582) c393trrl c393trrr (by decide +kernel) c393trrl_closed c393trrr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086739752742) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1300032927269) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1036704637
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff343323337ccd03043c103343cd
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff303cc3f33fccf0e0fcb3f20c3bf0e
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1039904637
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcff0e0cc830e3c380f3
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1046304637
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc383320f34fcdff3430e
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1049504637
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f00cc0f3000c0c30f0c3f30
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0034c0d00040c10f07c0d
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30e3c3bf0e0038c0eff340320ccbc0e
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1052704637
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38f0efc38c0e00c8332003bc0e
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1062304637
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf83320f34fcdff3433e
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1071904637
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0cc833e3cf80f3
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1078304637
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf83320f34fcdff3433e
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1081504637
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf83320f34fcdff3433e
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1084704637
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcd0cc80f2f3343cd0f040cd3334fcd
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f333fbcfe3cfbf3e03f83fe
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1094304637
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2518000e2a134600038a8a51200012300020d4fb9ca258000e2a0002000048ca25200012312948000180000000006000448000180a2520000601344800048c
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa79c8040020003525a528000d31004a00714c40000000c80689a00034c42528000d31004b806a9bc25e6000e2a004600718a82512000d31134a00034c4
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2836289042600) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa52801c68c40020e31a31a26801c68c494a0071a314d2801c68c53448071a31a51201c68c694480035252512000d4953448003525251201c68c404a0071a31
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20e2a65e0000353ce0c94a006a6264d2801a989a94a006a626a51201a989804a006a626000001a9e48944806a6264d1201a989a89a006a626
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20267341133) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2788641748261) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x711a9e01a80018000), (unpackWindows 12 3 5 0x12f4a5134a1294a2680252944a689251344a40020000), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2836289042600) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20267341133) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2788641748261) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1097504637
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c35477908ca00034cc7328000d3300ed806abc476ee000e6a004d806abc463b601aaf100020d51d9c651200012328ca000048c651200006000000000180011200006028948000180000800012309bb80039a8
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a39739039801ce8a58e60073a296518000e8a5cca0003525a328000d4940460073a296512000d4940002a397110008000d4940000003201731c35477928c70d51de40000a89c8048ca0003525
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 603188436452) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x39801aa34a8ca006a626011801aa3488ca006a62663b601cd574000006a892732801a989804d807355d6398a8e5d459462a397510118a8e5d440e62a397396398a8e5ce59462a397390398a8e5d440ed807355d
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28ca0d51cb3232835472cdcca0d51cb3731c35472cc0070d51cb3231c35472ce8c70d51cb300003544e0dcc70e6a66ea31c39a99b80070e6a66e651801aa3480020e6a66e231c39a99b80020d51cb3
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711008032978) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18834757433) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 17 3 5 0x31db03b6026e8ca399423294639cc7118e001cca318e601cc0118ca240020000), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 603188436452) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711008032978) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18834757433) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1100704637
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3f3cf0f033c3cf00fc
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff343323337ccd03043c103343cd
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff303cc3f33fccf0e0fcb3f20c3bf0e
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1103904637
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13201aaaf096c80034c4cdb200012300020d4fc9c266a000e2a0002000048cb65200012332948000180000000006000448000180b6520000602d6c800048c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdb2000d49404b0073b31b652000d49496c8003525b5b2000d49400000032010000a79c806d9b0003cccb5ac000f33336b0003ccc012c01c73300020003525
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 647197899980) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5b201a989b36c806a626013201c5554000006a79225b201a989ad6c8073b31cdb201cecc6d9b0073b31b5ac01cecc736b0073b3125b201cecc40020e33b31
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d9600039ab011801c66ac96600039abb598000e6af36600039abb66c01a99980020e2a66625ac01a999ad6b006a666cdac01a99980000d4f383
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20133095014) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 647198358321) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x711a9e01a80018000), (unpackWindows 12 3 5 0xcdb36b6496c8099b66d9b5ad6b12d6012d6ca40020000), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 647197899980) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20133095014) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 647198358321) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1110304637
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c408tll c408tlr
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc383323f37fcd0c3bccd0334ccd03043fc3ff3ffc0f043cd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1113504637
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccd0034c0d00040c10f07c0d
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30e3c3bf0e0038c0eff340320ccbc0e
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1116704637
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f340cdfff00c10f04ccd
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0e0cc800e303830e
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1119904637
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff03c3c0fcf03cfc0003c
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c411tll c411tlr
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0f0e030cc03320cf343fcd00c380ccd0033430cd003043f3c003f00cfc00f043ccd
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1126304637
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c412tll c412tlr
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcf83323f37fcd0cfbccd0334ccd03043fc3ff3ffc0f043cd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1135904637
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0f3c30f3c3c0cf3f3c
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f340cdfff00c10f04ccd
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f30cf8f3efcf8cf3
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1142304637
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343c10337ffcf3f03fc3ff00c1
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcf83320f34fcdff3433e
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1145504637
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c415tll c415tlr
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcf83323f37fcd0cfbccd0334ccd03043fc3ff3ffc0f043cd
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1148704637
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcd0cc80f2f3343cd0f040cd3334fcd
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f333fbcfe3cfbf3e03f83fe
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 1151904637
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0fcf0fff0000f0303c3c3c0fcf0000c030303c0c0f3f0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e033cc3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1034344637
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e00cfcfdc008c0e03f70fdcf04fc1ff04cfd
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 523144637
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300f0020038c0e03040fd00c0c3000f0002
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1163144637
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333000cc30330c0380cc20003800ce3000800fd00008003c000c030300030400c2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 524744637
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30c30c0cc30c03800f2033c8030e00cc800fd300c8003c000c03030003040f32
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1164744637
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303cccf3033800e30383cec0c80fd00c803c00c0c3003043f2
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 207464637
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304c3c03f30fc03c30f000c0c30f0c003c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00fcfd00c8c0e03f70fdcf04fc1ff04cfd
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 527464637
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00c0c30f0c0c3c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef038c3203f4cfdf3f7c32
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 9548904637
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0300040c100c0c3000f00fd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 3596904637
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333b033cff70fd0ff4c0ec3040010304cf000c0c3000f00fd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 16396904637
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0f0c010304cf000c303030c003c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccec0cf3fd03f70fd0ff4c0e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 1166024637
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303f4cc230380c100c0c3000f033d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1167464637
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff003c00c0c30f0c3c3c
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c8c0ef03bcfd03040fd33f4cf2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 3788904637
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303b03333cc0c100c0c3000f00fd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 16588904637
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf3f3f40fd33f403c00c0c300304c0e
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1051144637
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0ef03800203f4cfd00380c130f00fc03c003030c3c3000f03c1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 412744637
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0f3000c0c300cc0cf0
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0e3338c0e0ff4032003830e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 476744637
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04c3c03f00f000c0c30f0c003c
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ef0380320f040fd33f400e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 732744637
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e03cc00e33f40323038c3c0307c3000c0c3000f00fd
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c436M : Machine 4 := unpackMachine4 1052744637
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e03cc0320038c0e03f4cfdfff00c10f07cfd
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1116744637
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3303bc0e00c80fd33f400e0304c3c03f3c3000c0c3000f03c1
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 10270824637
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0c8c0e003f03203f70fd00c8c32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 23069224637
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70c100f700100c0c3000f00c1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00ff0c2c3f4c020308cc2
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23069864637
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccce00fcc0e0ff40c23c380c100f033c3cc003030c033033c00fd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 23070824637
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc130f40c1c304cc100f303c00c303030c3c01
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcf2303803f03cb0f203f70fdf0c8cf2
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23071464637
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc10f3f0f33c0c3f003fc000f3fcf000fc3f030000c03030fc3c0f03c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f000fc3cceff338f03f0c338300efc03800f23c3f4f3fd033cbf0ce
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 24796904637
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307ffc0c043fc33f3cfc3ff3c3c00f0c3c03c003030c3c300fc00fc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f030c3c330380fd33f7cfdf038c3f
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1066344637
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f8c3efff7c02f0f83fd03040fdf3c003030c0cf000f0ffd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23083144637
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c3e03f80c100c0c3000f00fd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23084744637
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cfef3f8ffe30f80fdf0c803c00c0c300307c3e
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 23660904637
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0c100c0c3000f00fd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 24300904637
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f83fef0cc0c100c0c3000f00fd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 16698344637
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03f80c100c0c3000f00fd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 123144637
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f000f3c3000c0c3003c3c3c
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83030ff8cfef3f8ffef0f83c230f8cfd0f040fdf3f40fe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 187144637
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0c3fe33fbcfe3ff8c3ef0fbcfd03f4cfd0f080fe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 443144637
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f033c0304cf000c0c303cc0ff0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe3ff80fe0f08c3e3cf8cfe
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 507144637
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30403c0cf00013cc0cf000c0c300cc0ff0
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f83fe3ff8f3e0ff43c230f80fe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1083144637
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ffdfff43c233f7cfd03043c103f43fd
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1147144637
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f033c0304cf000c0c303cc0ff0
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fe3ff80fe0f08c3e3cf8cfe
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 16699944637
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fe33fbcfe3ffbc3e0fc8c3e030403030c003c03f40fe
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 124744637
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fe3ffbc3e03f83f233f7cfd30f8cfe
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 188744637
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0ccfe30f80fe0ff80fd0ff403c00c0c3003043f2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 444744637
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f83fe3ff8f3e0ff43f230f80fe
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 508744637
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3013ff3ffcf3f00fc33f03fc30f03f000f3c3000c0c3003c3c3c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c30ff8cfef3f8ffef0f83f230f8cfd0f040fdf3f40fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 764744637
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc103f7cfc3ff3ffc00f3c3c00c0c30f0c0cfc
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcfcfe0ff8ffef0f80fef3f43f230f8cfe
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 828744637
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfd3ff40c100c0c3000f00fd
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfef0f80fe33f83fe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1084744637
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c10ff0cfcf3f0ffcf0f003c30f3c3000c0c300fc00fc
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff8c3ef0fbcfd03f4cfd0fc80fe
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1148744637
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff8c3ef0fbcfd03f4cfd0fc80fe
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 9021544637
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3073013c04c0103f30fc0c0703cc3c003cf0c0030c0c0c3003c0c3c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33fc3e3308c3ec03f0fdccf40fd3f04cc10f073c10cf4cfd
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 10301224637
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30230f80c100c0c3000f00fd
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 10301864637
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cf3e0ff430230f8cfe
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 10302024637
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe033cc3e03f43fd0c08f3e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 10302824637
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033cf32c3f4332cccbf32
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 10303624637
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe033cf3e0ff433230f8cfe
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 12028904637
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff8303033cf3e03f43fd30f8cfe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15422184637
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f7c0230f80c100c0c3000f0c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 15423784637
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80fd33f7cfd0304c3d00c0c3000f3c3d
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 18492904637
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0c100c0c3000f00fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 19132904637
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80c100c0c3000f00fd
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23101224637
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80c100c0c3000f00fd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 23101864637
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcf3e0ff43c230f8cfe
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23102024637
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfbcb5eddbcde7604d72d0103b5eddbcde7756bf2d379dbdafcb481f756bf2d207d8135cb4de760003290002000038c81f60003290fbc8000180000000006000438000180cef2000060207dbdafcb4
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc80400035f2201002156bcf733bc8009dd40020f6bcf7000801353dc040e002775000255afbc8000804d6f233bca6addbc040e9ab76f0fbca6addbc0008f6bef20fbc8009dd4
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555349945788) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ef2f6bdbbb3bcbdaf6ee000156be50800001359120000f6be508103bdaf6ee3ed6000123b79d80035e501160001238002000359d0000d7de04400026b781181f6000d7973b5800048e
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x81f69ab5f9f79da6ad7e781f6d7b5f9e07d8009aafde760026abf79db5ed7e700209ab5e7f3bc81356ee0020d7b5e7c10381356ee3ef356bdbbb3bcd5af6ee3ef204d5bb80020009aaf
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69748848366) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40575489) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4d6ad7bdaf4d5ad7b40048000), (unpackWindows 8 3 5 0xde7703ef3bc9f790020081c0020000), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555349945788) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69748848366) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40575489) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 23102664637
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xde7757c72f007d8175cbc01f717c72f379dc5f1cbc01f757c72f0002000048c04f600032b27bc8000180000000006000448000180cef2000060379d8000cac
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8000da9413d80036e5000ef8bf770003aeafddc0000000c804009800bdd43ef2002f750fbcaeafdc43ef2f8bf7133bcbe2fdc4cef2babf7133bc800bdd4
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821851335868) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ef357c5fbb3bcd5f17ee3ef317c5fbb3bcc5f17ee000f57c5fbb3b6800058e000005d6648046800058e000117dce0800055f73829eda0001638003c5f17ee
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7daeaf8e7de76babe39c0002eafbcf01f6f8be39f79dbe2f8e70008002eadc13d800bab73ef205d5fbb3bc81757ee0000f8bee7f79d800bab7
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2551666670) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821849818853) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5d6af8c5f15d5ef8bc0058000), (unpackWindows 9 3 5 0x6f3b04f603ef3bc9f790026001c0020000), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821851335868) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2551666670) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821849818853) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 23103624637
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x95c8133bb4cdf204ceed095ccdafbb42572f6beed337cbdafbb4cdf336beed0002000038c25720002e92b9b8000180000000006000438000180be6e000060337c8000ba4
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000d7c4806b9b8009ccc000804ceb1004a8009cccbe6e0027332f9ba66dcbc0008f6beb1004aa66dcbcae6ed7b72f2f9bb5edcbcae6e99b72f00024dafac4
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20054990012) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9bbdaf6e6012b36bdb9804abdaf6e6000136be2480000133892ae6ef6bdb9ab95800048ebe56000123b37c80035dd0008000d67495c80035dd011600012380003daf892
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x95ca66d7dfcdf299b5f7c95cb5ed7df0008d7b5f5c002266d7d7cdf2d7b5f7c00200099af257200266beb9b81336e6be6f36bdb9804a81336e6be6e04cdb9b37c80099af
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996760671974) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40309249) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4ce6d7bdaf4cdad7b40048000), (unpackWindows 7 3 5 0x19be495cdf37ae6e02540020000), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20054990012) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996760671974) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40309249) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 24508904637
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0c0c100c0c3000f00fd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 24828904637
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f000f3c3000c0c3003c3c3c
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff0fbcfd30f80fd03043c133f43c3
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 25148904637
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f3f3fbffe03fcc3e33f4ffd030403030c003c03f7c3e
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 157104637
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 221104637
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380f03003f430fd00f08303c003f0f030000c03030000f000c1
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 413104637
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c030f0fff03fcc0f3f0000f03c303f0c0f030000c03030030c03f30
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce03c0c03c20f3f43ffd00f3800fd0c3f40cfc0fcf000fc003040cfd
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 605104637
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f03f3c0c0f0fff0000f00c3c3fcc0fc300fcc0f030000c030300f0c0f3f0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0303c0c0fce00f0803ce0000c0cfd0f3f400fd033f000c10c3f43ffd
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 797104637
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf04f3c1303f3c0fc00304303ccc0f0f030000c03030000f000fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc03ce30f3b30fd003f430fd00f0bc3ce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 861104637
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fd303f3c0fc00304303ccc0f0f030000c03030000f000fc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc03ce30f38f3c200f0833c2fcf0bc3ce
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1053104637
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300f0803ce03f3830fd0030403c1003f43ffd
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1245104637
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0303c0fcf000fc3cfc0fff0000c030303c0c0003c
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f300f0803ce003f430fd0fff40fce
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 253104637
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff80fc3003f430fd00f08303c003f0f030000c03030000f000c1
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 637104637
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f03f3c0c0f0fff0000f00c3c3fcc0fc300fcc0f030000c030300f0c0f3f0
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0fc30000c03fe03ff80c030fff40cfd0f3f400fd033f000c10c3f403c2
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 829104637
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300ff80ffe0fff430fd0cff403c200304303c003f0f030000c03030000f000fd
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1277104637
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff80ff3003f430fd00f08303c003f0f030000c03030000f000c1
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1293424637
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c203380c100c0c3000f00fd
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2573424637
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f43c2033800100c0c3000f00c1
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3853424637
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00083c203380c100c0c3000f00fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 7693424637
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c203380c100c0c3000f00fd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 8973424637
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f43c2033800100c0c3000f00c1
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 10253424637
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00083c203380c100c0c3000f00fd
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 14093424637
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380c100c0c3000f00fd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 15373424637
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030403c00c303030c303c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cec33b3c203f70fd0f08fc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 16653424637
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0cec33b3c230083c23f0800203f70fd030403030c003cc307002
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 20493424637
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff0ffc00f000c0c30f0c03f0
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfcf0f00fc33f03fc
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c505tll c505tlr
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03f3f3bfce03fc0cefff43c20ff40fd33f7cfd3ff43ce
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 21773424637
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380c100c0c3000f00fd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 157424637
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3c203380c100c0c3000f00fd
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 413424637
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383030f080fd0ff40ce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 477424637
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0ce0f383fd03040fd0f0833c3fc003c3cc003030c033033c0001
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 797424637
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc0f00c100c0c3000f30c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cecf08fc2ff0b0ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1053424637
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003f0303c3ffc0003c0ccf00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33303ccc03ce003380cce03f3833fd0fff400fd0030403c10c3f403c2
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 1117424637
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383330f080fd0ff40ce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 1325424637
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3fb3c2c3f43c23f08cc103070c100f0030c0c0c30c0f00fd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 2605424637
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0f3f083c2cf080fe03f40c1c30403c00c0c30c0070fd
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 3885424637
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03fb0fecf0b0020f08fc2c3f70c103f403c00c0c300304002
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 7725424637
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203f80c100c0c3000f00fd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 14125424637
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f403c00c0c30f0c3c3c
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fcffe0f080fe0ffbffe
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 15405424637
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff080fec3fb3c203f70fd0f08fc2
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 16685424637
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3000f30c1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2f0083c2cf0bfc2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 20525424637
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3f0f080fe03f4cfdf3f43fe
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 21805424637
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80c100c0c3000f00fd
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 23085424637
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203f80c100c0c3000f00fd
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 445424637
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0ff40c103f43c200f0cf03fc033000c0c303cc033c
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 1280784637
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03f43c200f003030c00c1
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 2560784637
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0fd03083c200040c100c0c3000f003d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 3843984637
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200380c100c0c3000f00fd
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 3847184637
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c2003800100c0c3000f00c1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 3859984637
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200380c100c0c3000f00fd
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 3863184637
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f43c2003800100c0c3000f00c1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 3875984637
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80c100c0c3000f00fd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 3879184637
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030403c00c303030c303c
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c03e033f3c203f70fd0f08fc2
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 3891984637
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cffe03f83fefffbcfd0f080fd03043c133f403e
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 3895184637
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200f80c100c0c3000f00fd
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 5184784637
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003003c0c100c0c3000f00fd
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 5248784637
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f00040c100c0c3000f00fd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5312784637
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f03040fd00c0c3000f0002
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 5504784637
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003003c0c100c0c3000f00fd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 5568784637
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f00040c100c0c3000f00fd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 5824784637
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08033003c0c100c0c3000f00fd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 5888784637
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c3f43c2cf08033
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 5952784637
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c033cf08fc2c0ccc0203f70fd030403030c003cc3043c2
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 6208784637
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08033003c0c100c0c3000f00fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 7680784637
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0ff40c103f43c200f0cf03fc033000c0c303cc033c
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 10304784637
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c2030c0c100c0c3000f00fd
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 10368784637
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f0f08302030800303f40c100f403c00c0c300004002
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10624784637
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3c203f43fd0c080c3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 11648784637
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20c0c0c100c0c3000f00fd
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 11712784637
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f080030c0c0fd000803c00c0c3003040c2
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 11904784637
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f080fd0ff43030cf0ff000f0f3000c0c3033c00c1
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 11968784637
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c303033c3fd03040fd0f0833c3fc003c3cc003030c033033c0001
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 12288784637
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc0f00c100c0c3000f30c1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3ccff33033c333cf08fc2ff0b333
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 12352784637
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c2300bc02330b0c103f403c00c0c3003070fd
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3ccff33c03fc330ccf0333f0bfc230cf333
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 12608784637
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f080fd0ff43330cf0ff000f0f3000c0c3033c00c1
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 16643984637
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0e03ff3c2c3f43c23f08cc103070c100f0030c0c0c30c0f00fd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 16647184637
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08c0e03f40c1c30403c00c0c30c0070fd
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 16659984637
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230380c100c0c3000f00fd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 16675984637
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f003c00c0c30f0c3c3c
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefff8c3e33f7cfd0f083fe
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 16679184637
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff08c3e03ff3c203f70fd0f08fc2
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 16691984637
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c3000c0c300fc3c3c
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0ff8ffefff83c230f8cfd0f040fdf3f4cfe
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 16695184637
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80c100c0c3000f00fd
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 16698384637
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03f80c100c0c3000f00fd
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 16701584637
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80c100c0c3000f00fd
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 17984784637
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfc2c3f43c2cf0bfc2
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 18048784637
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fffc2cf08fc2f00f0fdc3040fdc00403030c003c03043c2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 18112784637
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3000f30c1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc003cf08fc2ff0bc03
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 18688784637
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fcfc2c3f43c2cf0bfc2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 18752784637
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd30080c100c0c3000f30c1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff033cf08fc2ff0bc33
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 20541584637
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0f3fcfcff003fc3c3f3f0fc0cff3f03c000f0f03c00fc000300c0c3f03003fc030fc
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffc00ff3cffbf3fe03ffc03c23c3f7f0fd03f04fffcffff000c1003f433fe
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 24704784637
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0ff40c103f43c200f0cf03fc033000c0c303cc033c
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1104637
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff43c20cf00c103f4cf03fc033000c0c303cc003c
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1310064637
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c03c20cf3800fd003040fc13c3f403fc3c0f030fc00fc000300c0c3f030000f00f01
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 3870064637
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c03c20cf3800fd003040fc13c3f403fc3c0f030fc00fc000300c0c3f030000f00f01
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 7710064637
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf53a729ca8040e000ea90103a55baa43d4e01a72a0002000038c0000000060004380001803d4e000060207a800038c
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x81ea34a8fb000800693dc0020ada4f700020069bc8010f94ab6c0002254c3bc00009531f000022b69bc8
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18133200304) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x81ea000d2740006d378110008000d2740006d322010000000c804000298f201000034c88040000d37811
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2194a987c103a729556002034a987c0002b6991281eb94e5274002255b49d000001a64481038069556
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2231920465053) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2232012678124) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x956f29c8d394a9994a86952b694e5201a40018000), (unpackWindows 5 3 5 0x40f50020081c0020000), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18133200304) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2231920465053) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2232012678124) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 10270064637
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf33a6e9ba8038e000e6900e3a5599a43cce01a6ea0002000038c0000000060004380001803cce0000601c79800038c
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c79dd2a3e4001caca4f50007254c3d471e634a8f90002254cac0038f74ab2c00020069ac00008aca6b0000700693d4
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61082873008) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c798d3749d0000a655c44002000349d71e6000d2740000d35711000034c080400065302010000a6408040006535711
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d74a987c0e3a6e954e001c34a987c000254c83a001c956527400000698120000aca60e80e3806954e
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956858000541) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9566e9b8d374a9974a86952b294dd201a40018000), (unpackWindows 5 3 5 0x38f3001c071c0020000), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61082873008) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956858000541) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 14110064637
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x39b9be6ea0f36e6f9ba8039a9be6ea00e68069ba83cda01a6ea0f36a6f9ba8038e000e691c79800038c99e60000e30f33800018000000000600043800018000080000e30f3380039a4
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cce34de7900e3df379e499e79be4f72679a6f93dc71e79be4f700e38d379e499e601a4f7000766f93d471e601a4f7000700693d400089be6b0000266f9ac0001c9be4f51c79a6f93dc
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537303744) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x71e77cdf2d6679df37cb599e634df2d40070d37cb571e634df2d40075f37cb571e6000d2740005f357110008000d2740005f302010000000c8040000d30201000034d5c46679800349d
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x71e77ca9a7e679df2a69f99e634a9a7c0070d2a69f71e634a9a7c0075f2a69f038f9be55380e3a6f954e3cce9be55380e3806954e00009be60e800066f983a3cce01a5538f33e6f954e
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 432146) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044716419556) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be537cdf371a6e01a40018000), (unpackWindows 7 3 5 0x133cdc79800e3cce071c0020000), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537303744) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 432146) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044716419556) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 1342064637
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c03c20cff800fd003040fc13c3f403fc3c0f030fc00fc000300c0c3f030000f00f01
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 7742064637
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb9f6b6f6eb0f73806bdb4b9f6000eeb0fbbadae49c048e000eeb0123adbdbac3eee0000e30002000038c91ee0000e30f738000180000000006000438000180ddce000060247badae49c
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237abcd0002401acf900002dae8c8ddd3d5b7ae00022dae3c4000801af3437748d6deb8010fd5b7ae00438d6deb83dcedeaf6d3773b7abdb43dd235b7ae0f74f56deb8
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3810575957428) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3eee000d6740022dbd59d0008000d6740000d799110001d5e644647b800359d000035d080400000032010000d74480647bf56d3f491ee35b4fd0fbb8d6d3f43eefd5b4fd00007574201
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf73f56d76fddcfd5b5dbcf738d6d76f002435b5c7c009756d71fddce35b5dbee7d806b6de048edeadb7800037aba123eeeb6f5694000006ba12048e01adb7ae7db7ab6de
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2507100902821) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2474292196) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b7ab6bbab68d6d6f5601ac0018000), (unpackWindows 9 3 5 0x5cfb3eef23dc0096ee73dce091c0020000), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3810575957428) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2507100902821) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2474292196) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 14142064637
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303000fc030fc
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffbf3fe0fffff0fd00f0800fd003040fc13c3f433fe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16702064637
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc03c20cff800fd003040fc13c3f403fc3c0f030fc00fc000300c0c3f030000f00f01
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 20542064637
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0f3fcfcff003fc3c3f3f0fc0cff3f03c000f0f03c00fc000300c0c3f03003fc030fc
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3fe0cff8f3fe03ffff0fd003f4f0fd00304fffcffff00f0103f0403c2
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c581M : Machine 4 := unpackMachine4 21822064637
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9e6e95b66900ec8069bac038e95b6691d9b80039a49e6e000e691d9ba56d9a4cde60000e30002000038c71e60000e30f338000180000000006000438000180bcce00006000e380039a4
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22da9ac0001c01a4f53379b52bcb4001cd4af2d1c79b52bcb4000801a6b000070d2bcb471e634af2d0f3cada9bacbcf201a6eb00ecada9bacbcf2b6a6eb33798d2bcb4
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047032929196) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a60480002da983a71e695b5394000256d739001c95b5397379a56d4e571e6000d27400035357110008000d27400035302010000000c8040000d30201000034d5c47379800349d
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf3cb52b6dfbcf2d4adb7ef3c8d2b6df03b234adb7cf3c8d2b6df03b2d4adb7e79bada95ce001c34ada7c0e3ada95ce766e01a573a79b80695ce766eb6a5738007352b69f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61069497806) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1926927316) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 11 3 5 0x179e4f3c81d99e6eecdf379b8f3001c071c0020000), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047032929196) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61069497806) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1926927316) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 23102064637
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x337c8069bac71f295b6eb2f9b80039a4038e000e690f9b80039a471f201a6eb0002000038c71e60000e30f338000180000000006000438000180bcce0000603379800038c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700693d4001c95b4f50002256dac0be6eb6af2d00020069ac00008d5b6b02f9b8d2bcb4038eb6af2d00e38d2bcb471f2d5b6eb337cb56dbac3e6e34af2d0f9badabcb4
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538152774572) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe380695ce3e6e01a5738000256d83acde6000d27400000698120000d5b60e80002db57110008000d2740002db02010000000c8040000d30201000034d5c45c79800349d
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x71f2b6adb7f37cadab6df001cb6ada7dc7c8d2b6dfcdf234adb7cf9bb56d5e6be6ed5b579af9ba56d5e6038e95b5798f9ba56d5e6038ed5b57980070d2b69f
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271557551566) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1935070164) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b52b6adab1a5601a40018000), (unpackWindows 10 3 5 0x337cb8f9be6e7cdf379b8f3001c071c0020000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538152774572) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271557551566) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1935070164) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 68784637
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303c3c0f0c3f0000f0303cfc0c003f0000c030303c0c303f0
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f04c3fc0030700c1cc3f003fcc03f0c0fc0c3f303fc
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f0b30fd3c3f403c2003f700fd33f043fc1cff0430fd
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f0f0333c0c3f030cf3b33ce00f3b03ce30f380f03
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 75184637
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc30fc0003c3c0f003f0000c03030fc0c303f0
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc103f070fc133f0400c100ff303fc30ff300c1
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cec0f08c3c2c00380002003f700fd3c3f403c2
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0ccf030fc0c0f03ccf380003c000f0f03
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 84784637
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c3fc3ff000f3c3c
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f4ffc33f3cfc0ff3ffc
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff383c20ff4ffdfff43ce
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 87984637
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 91184637
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3020f08ffdfff400233f7cfd03043c103f43fd
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfceff380033c3bf0e303bc0e0c383ce
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 100784637
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 103984637
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83030f083fe3ffbcfd3ff40fd03043c133f7ffd
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 116784637
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 119984637
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0c3fefff43c23ffbcfd0ff40fd03043c133f4ffd
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 123184637
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 132784637
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 135984637
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 139184637
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f0000100304003c000c030303c0c0303c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03ce0000c000e0c3f4000200f0800ce
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 148784637
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfceff383c20ff4ffdfff43ce
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 151984637
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 155184637
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff033c3cf00fc0f30fcc3c3000c0c300cc00f0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c083fd3ff7ffd03f4cfd0c040c10f07cfd
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c3ce3f3bfce0c38f0e0038c0ef03bf0e
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 158384637
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00f08303c003f0f030000c03030000f000c1
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 164784637
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe33f7cfd03043c103f43c2
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 167984637
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffef3f4ffd0f040fd33f7ffd
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 180784637
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0c3c20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 183984637
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83030f083fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 187184637
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe33f7cfd03043c103f43c2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1537584637
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f080f0300f0c00c1000c03030000f000fd
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 2817584637
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c30f083030f0c3fd00f40fd000403030c003c03040c2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 7937584637
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c30ff43c20c0c3c3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 385584637
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0830303040fd0ff4ff000f0f3000c0c3033c033c
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 449584637
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0830303f400103043fd00f0cf03fc033000c0c303cc033c
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 772784637
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fccc0f000fcc03f0003c000c030303c0c0303c
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7f3c1003f733c10030700c10cf04f3c1
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f38c3c2cc3f403c2c0f0bc3c2
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 775984637
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f4f3c10030433c1fcf07303c303f0f030000c03030000f3c0fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff3303ccc3f33cfccc03ce30f38c3c2cc3f403c2f0f0bc3ce
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 788784637
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e5ae8d8026cd746bb136ae5ae5c4b556dcb72e136a8dae5c4001236ba36136a800058c026c000ead2d55800018000000000600045800018000080001632d55806dcb8
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4766483000036c920c09b006d7560000e8ecc08000006d912026cdcb5d5936a8db96ad4dab96e5ab400200036ad0012e8eec6400035d1da54daa000dab4004806db49
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d1de5b91b72d7472d70dae6e5a01b40018000), (unpackWindows 5 3 5 0x1364daa00240020000), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 798384637
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f3303c000c030303c0c0c0fc
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f3300f38c3ce0c3f730fd00f0bc3ce
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 804784637
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f000c1cc3f0c0fc0c3f0f0fc3c0f0003ccc0f0f030000c03030fc0c3f03c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fe03ccf33fe30ff833fe3cffbf0fd00f0b30fd003f430fd3c3f403fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 807984637
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3300ff8c3fecc3f400fd0c3f403c200307303c303f0f030000c03030000f033c1
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 820784637
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c0003bbc4e2e00016317bb800058c6eee00016337758000180000000006000458000180c5d60000600002000058c
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31758df16ec6b5a01bf71138b8df15cc001237c6782eb6806fdc45b76000eef1add8003bbcc5d601bf7116d6806fdc4
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211964464060) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bb80037ad0000f8cfa9400200037ad4e2e000deb400000032015b5a37c5bb1ad68df16ec0270f8cefd0004c67dc19
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdf44835b7601be379add806f8de00013e9920c09c006f8de001201bf144000467d302000001be84aebd806f8de
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757534125) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3210100020972) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x233ebe331be201bc0018000), (unpackWindows 14 3 5 0x1addadbbbaf604e1bbbaf774e2ed6b56d6dd6dc5d600240020000), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211964464060) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757534125) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3210100020972) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 8513584637
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0833333080fd0ff43c20cf0ff000f0f3000c0c3033c00c1
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 9793584637
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc20ccccc203040fd0ff43c2
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 22593584637
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f0833333080fd0ff43c20cf0ff000f0f3000c0c3033c00c1
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 3457584637
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030700c130307003c000c03030000f000c1
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0b03c230f0bf0c2003f700fd3c30803c2
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccff33ffccc3f33c3ccccf33f3ccf3f33
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff30f3c33f330f3cfcff3f30cc3cf30f
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1028784637
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c8800048c00080001232298800048c4b22000123191480001800000000060004480001804c5200006000002dc7180
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x226a01ae6e18c600038ac011835ce2b08c600038ac011235baa7191480038ac8a58000e2b12c600038ac
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584873100) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11235cd7552c880035a56322000d69629880035a50000000c80400038e32010008000d6948c880035a5
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35b8e0d2c6006b646631801ad91a296006b6460008b9ad899914806b646011801ad9188c6006b646
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 440082) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 603577562316) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6b98d6e00d6b71c0018000), (unpackWindows 13 3 5 0x31914b224646298b18c4b184632296008c645202240020000), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584873100) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 440082) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 603577562316) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1031984637
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f000c10c0f03f3c003f0f3f03ffc0f030000c03030033c0003c
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce03ccc03c203f0803ce00ff40ffd003f430fd033f43ffd
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1035184637
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c1003f0303c0fcf00cfc3ffc00cf03cfc0f030000c03030003c0003c
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc03ce003380cce03f380fc20003800020c3f43ffd00f080f0e
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1044784637
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfceff383c20ff4ffdfff43ce
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1047984637
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3ce3f3bfce0338ccefff40c20f0bcce
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1051184637
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f0cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bffd0008302f3f43fd0f040fd33f4ffd
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff380333c3bf0e303bc0e0c383ce
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1054384637
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300f0803ce03f3830fd0030403c1003f43ffd
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1060784637
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1063984637
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1076784637
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1079984637
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1083184637
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f3000c0c30f0c3f30
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c20ff4ffdfff43fe
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1089584637
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0833303040fd0ff4ff000f0f3000c0c3033c033c
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1310704637
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc833ce003f400c103f04f0fd0c3f0003c3c0f3f030000c0303000fc003fc
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 3870704637
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380f0f003f4f0fd00fc8f03c0c3f3f030000c03030000f000c1
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 7710704637
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03c030f3fff0ffcc3f3f0000f03c30ff0c3f030000c03030030c03f30
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03c3c03f23f3f4fffd0cf3800fd3c3f43cfc3fcf030fc003040cfd
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 10270704637
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0003c3c0f0ff3c0fcc3f3f0000c03030fc0c3fff0
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03f20cf383fce033f4fffd0030400fd3c3f40c32
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 14110704637
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a01aeec0f37aef9bb03cde01aeec133480039ac0022000e6b1337806bbb004660001230002000048c9a66000123133480001800000000060004480001808cd20000600f3480039ac
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd235de790003df379e4000e35de790079e6f94dc9a679be5370f348d779e401e6bbe5370079806b4dc9a6601ad371337e6f9bb0002abbe6ec0f37e6f9bb0002b9be6ec2699aef94dc
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320617483184) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19be4e08000006b89200017cdf356699df37cbd000035df3540002ef93829a6635df2f411980035a501e635df2f400200035a54cd37cde79000000032019a66000d694079df37cbd
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9a677cb1e9c0000d6cac79a6635b1e9c0005f2ca9f01e635b1e9c079df2c7a73cd39be5939334aef964e000f9be5938003aef964e4cd201ad938008806b64e3cd2bbe5939334e6f964e
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044885452366) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044984855012) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf371aee01ac0018000), (unpackWindows 9 3 5 0x2339a6603cc008a6693cd2001c0020000), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320617483184) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044885452366) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044984855012) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 16670704637
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4f0fd3c3f3f0fc00304f03cfc0f3f030000c03030000f030fc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff3ce03cfc3f3ffcfc833ce00fc833f23cfc8f3ce
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1342704637
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe03f3cf0fd0030400fd00fc8f03c0c3f3f030000c03030000f003fc
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 2622704637
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd0030400fd3cff3f0fc0cff3f3fc0c3f0f03cfc0f3f030000c03030000f0f0fc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcff833fe3cff80fcf3ffc80ff20ffcbc3fd00ff4c3fd00fcbfff2
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 7742704637
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3de6b6b927000880039ac3de60000e300022db438c0466b6b92700002db418000080000e323338000180000000006000438000180bcce0000600119800038c
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f34e56dcb8010e35b73423348d6dcb8bcd235b72e2334e56dcb8bcce01aeed2333b72bbb40022b6e66b267badb99ac8cce01aeed2f33b72bbb4
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2644491909548) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x466b6e5694f79adb95a50466000d674f79800359d0008b6e567400000032010000da0c804119e56d3e4046635b4f90f798d6d3e43de795b4f90002000359d
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2333e56d75fbccf95b5d7c000656da478cce35b5d7ef338d6d75f0022dcadb3a67bb72b6ce0000dcae248008806b6ce99ee01adb380000d6da47
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 440466) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18225749200) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b72b6d32b68d6d6e5601ac0018000), (unpackWindows 8 3 5 0x99ee7bcc1198011bccf199c0020000), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2644491909548) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 440466) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18225749200) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 14142704637
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff3f3fc3c3f3f0fc0cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3fe03ffc3fff00fc833fe003f4f0fdfc3f4f3fe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 16702704637
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff80fff003f4f0fd00fc8f03c0c3f3f030000c03030000f000c1
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 20542704637
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 21822704637
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e95b629097aa56d8a4001e000e29097a80038a48dea000e290002000038c03e20000e31f138000180000000006000438000180ac4e0000602f58800038c
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f58b52bbb4000834aef300f88d2bbb4bd6234aeed00f8b52bbb4012eb6a6ab1f1bada9aac012e01a6ab1f1b8069aacac6e01a6ab2b1bada9aac
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438104275108) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e01a571897a80695c6bd6295b537400000697920000b6a5e4af58800349d000895b5374002000349d0000000c804000257320103e2000d2740f8a56d4dd
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f1bb52b6d7ac6ed4adb5df1b8d2b6d7ac6e34adb5c04bb52b6d7000034ae6fc000352b9bf001eb6a571897aada95c68deab6a571804b8d2b6d7
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438065460678) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592624588) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 10 3 5 0x2b1bbe37012f1bd497adeb103e2003c0020000), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438104275108) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438065460678) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592624588) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 23102704637
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9b80039ac01f201aeed3379800048c0022000e6b0f9b80039acbcd20000600002000048c0000000060004480001808cd20000600119800048c
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed7b7350f9bb5edcbcbe6ed7b72f00038d6dcd4cdf2f6beed0f9b8d6dcbc01f2b6beed337cadafbb401f2f6beed2f9b8d6dcbc
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113969076) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb6bdb98008806b6ce3e6e01adb3af9b806b6ce0000b6d4e080003db53820008000d69411980035a5cde6000d694000006b892
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2d7b5f7c07c8d6d7dfcdf235b5f7c07cb5ed7dfbe6ef6bdb9800035eda9fbe6eb6bdb98003bdaf6e63e6ef6bdb980000d6dac7
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072581768934) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6bd6d7b5ed1ada01ac0018000), (unpackWindows 10 3 5 0x337c80f9be6e7cdf37982330022001c0020000), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113969076) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072581768934) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 158864637
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce03c0c30fd00f0400fd00fc8303c003f0f030000c03030000f000c1
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 222864637
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0c3f23ff40f20338c3d03f403c00c0c300304cfd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 414864637
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030fc83ce0ff40fd33f4ffd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 478864637
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3f20f383fd03040fd33f4ffd
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 798864637
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f3303c000c030303c0c0c0fc
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f3300f38c3ce0c3f730fd00fcbc3ce
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1054864637
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0003c0c0f03f3c033c0f3f0000c030303c0c0fff0
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03f200f380fce0c3f43cfd0030403c1003f43ffd
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1118864637
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330fc83ce0ff40fd33f4ffd0cf0ff000f0f3000c0c3033c00c1
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c655M : Machine 4 := unpackMachine4 446864637
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3f20ff83fd03f4cfd3ff433c3fc003c3cc003030c033033c00c1
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1295024637
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b00fffcb3f23fc8ccec3f70c103f403c00c0c3003043f2
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 2575024637
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce3fc83f2cfcbff203f40c1c30403c00c0c3000070fd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3855024637
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40c100c0c3000f30c1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff2f0c83f2cfcbff2
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 7695024637
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f233380c100c0c3000f00fd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 8975024637
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8ccef33b3f203f70fd0fc8ff2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 10255024637
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc320fc8cce03040fd00c0c3000f0c32
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 14095024637
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3f70c103f403c00c0c3003043f2
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15375024637
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f203f70fd0fc8ff2
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 16655024637
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc8c3203f70fd030403030c003cc307c32
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 20495024637
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f383f2333b03f03f403c0304cf000c0c303fc03fd
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 21775024637
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2c3f43f2cfcbff2
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 2591024637
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f233380c100c0c3000f00fd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 7711024637
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830f0fc80fd0ff4cce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 8991024637
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f383fd03040fd0fc833c3fc003c3cc003030c033033c0001
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 10271024637
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14950e08f9b800050ecdce0000e0af9b800038200003850e0800200036a539ce0000e08002000048c0000000060004480001800000000c806e738000382
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70a3f01f2002a97c003aa92cd2000e05525980002a92a1f01f20552f28f9b800acd2cdf20002ea8007800383601f2000ef080038070cd2
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 448402) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaa2a9200e000280018000), (unpackWindows 10 3 5 0x337c80f9be6e7cdf373dce739ce001c0020000), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 448402) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 15391024637
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc0f00c100c0c3000f30c1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcccecfc8ff2ffcbcce
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 21791024637
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f0fc80fd0ff4cce0cf0ff000f0f3000c0c3033c00c1
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1327024637
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2c3f43f2cfcbff2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 2607024637
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe3fc83f2cfcbff203f40c1c30403c00c0c30c0070fd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 3887024637
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3000f30c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 7727024637
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00c100f0c3c0cf3cf03fc3c3000c0c3033c3ff0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33ccfe0ff8ffd33f43fd0fc8ffe
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 14127024637
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f403c00c0c30f0c3c3c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe0fc8cfe0ffbffe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 15407024637
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8cfef3fb3f203f70fd0fc8ff2
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 16687024637
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c83f233f80c100c0c3000f00fd
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 20527024637
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffc00f3c3c00c0c30f0c0cfc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0fccff33f83fe33f7cfd0fc8ffe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 21807024637
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c0c3000f00fd
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33f83fe3ff8cff
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 23087024637
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233f80c100c0c3000f00fd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 7743024637
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33f8ffe0ff40c103f43f200f0cf03fc033000c0c303cc033c
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14143024637
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fc0030433fc3c3f3f0fc3cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff00ffc0fff0fffc33fe3cff803f23c3f7f0fd0c3fbf3fe
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 20543024637
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fc03ff033fcfc3f003fc3cff030fc3c0f3f03c03fc000300c0c3f030000f0f0fc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffc03ff3cffbf3fe03ffc30fefc3f403f2003f7fffc003040fc13c3f433fe
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 21823024637
noncomputable def c686tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3b79000039a49ef330000038ccef330000038c013790000038c26f2700000180000040000038c00000000001800008700000180de6670000018076f330000038c
noncomputable def c686tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xde67b00069cacccf796a56d9a4de7796a56d9a4001db00069cacde7791a56d9a4de779000039a403b791a56d9a4ccf791a56d9a403b796a56d9a4
noncomputable def c686tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3605818318535076) c686tlll c686tllr
noncomputable def c686tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x76f335b52bdb4cef3300d2bdb40137900d2bdb40000e5b52bdb40000e00d2bdb476f3300d2bdb4001db4ada9cacde67b4ada9cac26f3b4ada9cac9ef3300d2bdb4
noncomputable def c686tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xeb72010000400075ddc000044adb5ddc00000000032010009b1a56dcd4cef335b52bdb4013795b52bdb40009b00003cd40009b6a56dcd4
noncomputable def c686tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2796278644915636) c686tlrl c686tlrr
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 685249147608236) c686tll c686tlr
noncomputable def c686trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9ef331a56d4ed013790000349d0000e1a56d4ed76f331a56d4ed76f330000349d9ef330000349d000001a56d711000006a56d711000040000349dcef330000349d
noncomputable def c686trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x111a56daa6013796a56d4ed00000000698920001100003aa69ef336a56d4ed013791a56d4ed0000e6a56d4ed76f336a56d4edcef336a56d4ed
noncomputable def c686trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3640702484796653) c686trll c686trlr
noncomputable def c686trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9b4ada95e6ccf794ada95cede7794ada95ce0009b000695e6de779000695ce000004ada98ba03b79000695ceccf79000695ce03b794ada95ce
noncomputable def c686trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x45b52b6efde67b5b52b6e726f3b5b52b6e70000400d2b6ef26f3b00d2b6e7000004adb5bc7001db00d2b6e7de67b00d2b6e7001db5b52b6e7
noncomputable def c686trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 482247) c686trrl c686trrr
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 74798520998) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1533768193) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x4adb5000756a56d1a56d5b52b00d2b4ada9000690000300000), (unpackWindows 14 4 5 0x26f3bde67b001db0009bde779ccf7903b7901379cef339ef3376f330000e0000400000), c686t⟩
theorem c686tlll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlll.values = true := by
  decide +kernel
theorem c686tllr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tllr.values = true := by
  decide +kernel
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3605818318535076) c686tlll c686tllr (by decide +kernel) c686tlll_closed c686tllr_closed
theorem c686tlrl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlrl.values = true := by
  decide +kernel
theorem c686tlrr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlrr.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2796278644915636) c686tlrl c686tlrr (by decide +kernel) c686tlrl_closed c686tlrr_closed
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 685249147608236) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trll_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trll.values = true := by
  decide +kernel
theorem c686trlr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trlr.values = true := by
  decide +kernel
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3640702484796653) c686trll c686trlr (by decide +kernel) c686trll_closed c686trlr_closed
theorem c686trrl_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trrl.values = true := by
  decide +kernel
theorem c686trrr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trrr.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 482247) c686trrl c686trrr (by decide +kernel) c686trrl_closed c686trrr_closed
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 3) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 74798520998) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 3) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1533768193) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1282384637
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fc83f2cfcbff203f40c1c30403c00c0c30c0f30fd
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 2562384637
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30703d03f700100c0c3000f00c1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cff2f3c83f2cfcbff2
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 3845584637
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb00ec3f70c103f403c00c0c3003043f2
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 3848784637
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc038ccf3fc83f2cfcbff203f40c1c30403c00c0c3000070fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 3861584637
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380c100c0c3000f00fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 3864784637
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c100f303c00c303030c0c01
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb00e333f3f203f70fd0fc8ff2
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 3877584637
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcb03ec3f70c103f403c00c0c3003043f2
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 3880784637
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303030c303c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb03e333f3f203f70fd0fc8ff2
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 3893584637
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfc3f83f2c0fb3fe03f403c0304cf000c0c303fc03fd
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 3896784637
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03e333cff2c3f43f2cfcbff2
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 5186384637
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8003c3f70c103f403c00c0c3003043f2
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 5250384637
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2000f0fdc3040fd000403030c003c03043f2
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 5314384637
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203f70fd00c80c100c0c3000f30c1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c003cfc8ff2ffc8c03
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 5506384637
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cff2c3f43f2cfcbff2
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 5570384637
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30400100c0c3000f3001
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fff20fcb3f23fc8003
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 5826384637
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3f70c103f403c00c0c3003043f2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 5890384637
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c0c01
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333cff2c3f43f2cfcbff2
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 5954384637
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80c100c0c3000f30c1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cfc8ff2ffcbc33
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 6210384637
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3f70c103f403c00c0c3003043f2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 11586384637
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c3f203f43fd000c33c3fc003c3cc003030c033033c00c1
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 11906384637
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0fc80fd0ff40030cf0ff000f0f3000c0c3033c00c1
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 11970384637
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c3f203040fd0ff4003
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 12610384637
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0fc80fd0ff40330cf0ff000f0f3000c0c3033c00c1
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 14111184637
noncomputable def c710tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x46a0001232699800048caa66000123235480001800000000060004480001804cd20000600002000048c
noncomputable def c710tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a6601ad391337ef3bcb03d5fbcef2c1337af3bcb03d52000e6b1337806bcb03d5e01af2c0f57af3bcb0
noncomputable def c710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319762934188) c710tlll c710tllr
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8000d69400bef3bcf00000000c80400b806bcf04cd39de67b0f54e7799ec002ebcef3c13348d799ecaa67bced39007aef3b4e401eabced39007a806b4e49a66bced392a99af3b4e49a67bced390f548d799ec
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927423304932) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4cd2bced939334806b64e3d5201ad9380006f3b38200019de77740002f3b382000001ae24807ae779dbd9a679de76f6a99e779dbdaa6635e76f6a9980035a5046a000d6966998d79dbd01ea35e76f40000d79ddd
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9de6bbc0000d7cbc7000e35e6bbc07ae76c7a79a679db1e9ea99e76c7a70022000eabea998d6c7a700019df2e7e6998d6c7a7000ebcef959334ef3b64e3d53bced938008806be56000fbcef95807a8d6c7a7
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053524473422) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652544972197) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bced79de7791af201ac0018000), (unpackWindows 10 3 5 0x11a80f5aa6734cc0089ea94cd2001c0020000), c710t⟩
theorem c710tlll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlll.values = true := by
  decide +kernel
theorem c710tllr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tllr.values = true := by
  decide +kernel
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319762934188) c710tlll c710tllr (by decide +kernel) c710tlll_closed c710tllr_closed
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927423304932) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053524473422) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652544972197) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14143184637
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff000c1fc3f033fc3cff0f03cfc0f3f030000c03030000f0f0fc
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc30ff03ffc3fff0cff8f3fe3c3f7f0fd00fcbf3fe
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 15391184637
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cc1f307c3dc0f00c100c0c3000f30c1
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3f333bccecfc8ff2ffc833f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 16645584637
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0e33fcff2c3f43f2cfcbff2
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 16648784637
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff038cff3fc83f2cfcbff203f40c1c30403c00c0c30c0070fd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 16661584637
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c0cf3ff0f3c0ff000f0f30fcc3c3000c0c300cc0cf0
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3cefc3bcceff38ffd0fc8cfd03040fd0ff7c0e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 16664784637
noncomputable def c716tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2679af2bca099e60caf281c79af2bca099e6b62f282679806bca071e6b62f281c79832bca099e60003282679800038c71e60003280f33800018000000000600043800018000080000e31c79806bca0
noncomputable def c716tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38ec5b26b0f33b16c9ac038e35b26b2679f6ddca03cce000e6b0f338d6c9ac99e7d477282679ad1dca071e7d477282679811dca099e7dcaf281c79811dca071e6b477281c79f6ddca0
noncomputable def c716tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956885216416) c716tllll c716tlllr
noncomputable def c716tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ccf6ee66b1c79806bcb03cce8ee66b0f33e5799ac038e8ee66b00e3dbb99ac3ccec5e66b0f338d799ac038ec5e66b0f3380199ac3ccf95b26b00e380199ac038e35e66b00e3e5799ac
noncomputable def c716tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80477361c79811dcd871e7dcaf2c2679af2bcb0001ddcaf2c2679f72bcb0001cbcaf2c1c79832bcb099e60caf2c2679ad8bcb0001cb62f2c1c79ad8bcb0001c0caf2c1c79af2bcb0
noncomputable def c716tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2643955465392) c716tllrl c716tllrr
noncomputable def c716tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61175417260) c716tlll c716tllr
noncomputable def c716tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99e601acf900072d8b3e499e60000f92679f6ddcd871e60000f91c79806b3e40009db77361c79f51dcd899e7d477362679ad1dcd80008b477361c79ad1dcd80009d477361c79f6ddcd8
noncomputable def c716tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99e60474f900072d1d3e4001c0474f91c79f72b3e499e7dcacf91c79811d3e499e6bcacf900072f2b3e471e6bcacf91c79832b3e499e6b62cf90007032b3e499e60cacf90007772b3e4
noncomputable def c716tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956808012772) c716tlrll c716tlrlr
noncomputable def c716tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ccec5a27d00e3e5689f43cce35a27d0f3380089f4038e35a27d00e3b1689f499e7db74f9000776dd3e471e7db74f91c79f51d3e499e6b474f90007751d3e499e7d474f900e380089f4
noncomputable def c716tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ee5c44002000359d00016ed8804000000320100008ed880400023b9711038f6eda7d00e3a3b69f43cce8eda7d00e3dba89f4038e8ea27d0f33a3a89f43ccf6ea27d0f33dbb69f4
noncomputable def c716tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044722911732) c716tlrrl c716tlrrr
noncomputable def c716tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956807562212) c716tlrl c716tlrr
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2643956194520) c716tll c716tlr
noncomputable def c716trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf33e56c5cd3ccec5b17340e3e56c5cd000195e5ce4000656c7390000c5e5ce40e3b16c5cd99e6c5b1674007316c59d71e6c5b1675c798d6c59d99e6000d6740070d6c59d99e635b1674000316c739
noncomputable def c716trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d760023b5775d8008ed53ccf6ee5734f33a3b95cd038f6ee57340088008ed53ccf95e5734f33b1795cd038f95e5734f338d795cd3cce00657340e38d795cd038ec5e57340e3a3b95cd
noncomputable def c716trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61069170125) c716trlll c716trllr
noncomputable def c716trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x236edbb5635ddbb6ed58d768edbb5775ddba8ed500228edbb5775da3b6ed5dd768ea3b5775de568ed58d768ea3b5775db168ed5dd7635a3b5635db168ed58d7795a3b5635ddba8ed5
noncomputable def c716trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ddcad879c79f72b61e71e6bcad87a679832b61e001cbcad87a679af2b61e001c0cad879c79ad8b61e99e6b62d878000006b892046a000103abba800040e001cb62d879c79832b61e
noncomputable def c716trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804766105301) c716trlrl c716trlrr
noncomputable def c716trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430294462165) c716trll c716trlr
noncomputable def c716trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db76d180e3806b64e0000b62e2e811af72bdb2aeebdcaf6c8000011db46046abcaf6c811a832bdb2aeea0caf6c811aad8bdb2046a01af6cabba806bdb2aeeab62f6cabbaaf2bdb2
noncomputable def c716trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x46a0476dbabba811db6eaeebd47519abba811d466aeeab47519abbaf6dd466aeeabcad19abbaad8b466aeea0cad19abba8000466038eb62d938f33ad8b64eaeea01ad19abbaf72b466
noncomputable def c716trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044617016910) c716trrll c716trrlr
noncomputable def c716trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d76c5b2abf75db16caafdd7635b2abc0088d6caaf8d7635b2abc008b16caaf8d76000eabebbaf6ddb6e0022000eabebbaf51db6eaeeab476db811af51db6e046bdb76dbb75d8003aaf
noncomputable def c716trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d776ee6abf75ddbb9aaf8d768ee6abe35de579aafdd7795e6abf75da3b9aaf8d76c5e6abe35d8d79aafdd7635e6abe35d8019aaf8d7795b2abf75de56caafdd760066abf75db179aaf
noncomputable def c716trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2388052655) c716trrrl c716trrrr
noncomputable def c716trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75880323950) c716trrl c716trrr
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2644079982110) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1956760270237) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 5 0xedbbd47568e811db7728ee72bcb1791af20066ddb23b6cad8c5b06b6772b5e560cad6c5806bb7508ea32b431681ad000200018000), (unpackWindows 12 3 5 0xdd771aeebba823599e6e3cc008800e3cce071c0020000), c716t⟩
theorem c716tllll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllll.values = true := by
  decide +kernel
theorem c716tlllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlllr.values = true := by
  decide +kernel
theorem c716tlll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956885216416) c716tllll c716tlllr (by decide +kernel) c716tllll_closed c716tlllr_closed
theorem c716tllrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllrl.values = true := by
  decide +kernel
theorem c716tllrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllrr.values = true := by
  decide +kernel
theorem c716tllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2643955465392) c716tllrl c716tllrr (by decide +kernel) c716tllrl_closed c716tllrr_closed
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61175417260) c716tlll c716tllr (by decide +kernel) c716tlll_closed c716tllr_closed
theorem c716tlrll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrll.values = true := by
  decide +kernel
theorem c716tlrlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrlr.values = true := by
  decide +kernel
theorem c716tlrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956808012772) c716tlrll c716tlrlr (by decide +kernel) c716tlrll_closed c716tlrlr_closed
theorem c716tlrrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrrl.values = true := by
  decide +kernel
theorem c716tlrrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrrr.values = true := by
  decide +kernel
theorem c716tlrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044722911732) c716tlrrl c716tlrrr (by decide +kernel) c716tlrrl_closed c716tlrrr_closed
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956807562212) c716tlrl c716tlrr (by decide +kernel) c716tlrl_closed c716tlrr_closed
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2643956194520) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trlll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlll.values = true := by
  decide +kernel
theorem c716trllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trllr.values = true := by
  decide +kernel
theorem c716trll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61069170125) c716trlll c716trllr (by decide +kernel) c716trlll_closed c716trllr_closed
theorem c716trlrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlrl.values = true := by
  decide +kernel
theorem c716trlrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlrr.values = true := by
  decide +kernel
theorem c716trlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804766105301) c716trlrl c716trlrr (by decide +kernel) c716trlrl_closed c716trlrr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430294462165) c716trll c716trlr (by decide +kernel) c716trll_closed c716trlr_closed
theorem c716trrll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrll.values = true := by
  decide +kernel
theorem c716trrlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrlr.values = true := by
  decide +kernel
theorem c716trrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044617016910) c716trrll c716trrlr (by decide +kernel) c716trrll_closed c716trrlr_closed
theorem c716trrrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrrl.values = true := by
  decide +kernel
theorem c716trrrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrrr.values = true := by
  decide +kernel
theorem c716trrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2388052655) c716trrrl c716trrrr (by decide +kernel) c716trrrl_closed c716trrrr_closed
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75880323950) c716trrl c716trrr (by decide +kernel) c716trrl_closed c716trrr_closed
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2644079982110) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1956760270237) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c717M : Machine 4 := unpackMachine4 16677584637
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f003c00c0c30f0c3c3c
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbc3e33f7cfd0fc83fe
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 16680784637
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcbc3e33ff3f203f70fd0fc8ff2
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16693584637
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c3000c0c300fc3c3c
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffefff83f2f0f8cfd0f040fdf3f7cfe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 16696784637
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c3000f0cfc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffef3f83fefffbffd0fc83fd33f7cfd3ff7c3e
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 16699984637
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0f80fd0fc803c00c0c300304cfe
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 16703184637
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0f80c100c0c3000f00fd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 17986384637
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcff2c3f43f2cfcbff2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18050384637
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f00f0fdc3040fdc00403030c003c03043f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18114384637
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3000f30c1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18690384637
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcff2c3f43f2cfcbff2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18754384637
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0cfc3f03040fd00c0c3000f3c32
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 20543184637
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fc03ff033fcfc3f003fc3cff030fc3c0f3f03c03fc000300c0c3f030000f0f0fc
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff0c3fcf3fefcff80fff00fc8f0fdfc3f40fc1ffff000c1003f433fe
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 24706384637
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f203f43fd0f0c33c3fc003c3cc003030c033033c00c1
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1311504637
noncomputable def c730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20d2f38c00080000e32c78800038c3ce20000e3271380001800000000060004380001803c4e00006000000d2f180
noncomputable def c730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dac01a4f5004380699bc21ec01a4f50f660069aa8b58e000e29087980038a421d801a6aa2d660069aa8
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1057501493412) c730tll c730tlr
noncomputable def c730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dac34d6cc40438d35b3121ec34d6cc6c78800349d0000000c80400025e32010008000d274f38800349d
noncomputable def c730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e34a993cf6b0d2a61fb5ac34a987c8798069546000001a5e48f638069546b58e01a551887b0d2a61f
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121112898353) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099477972) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a5e01a40018000), (unpackWindows 11 3 5 0x16b58f6b10f621e679c6c78dac73d8e021c0020000), c730t⟩
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tll.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlr.values = true := by
  decide +kernel
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1057501493412) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trl.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trr.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121112898353) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099477972) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3871504637
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21e6000e290f38800038c000834bce300025d2f38c000034bc6000005d2f1800000000060004380001809c4e0000600002000038c
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c4f5ba675004380699bc010f5ba66f271380699d49c4e34d6ec0043dd35bb021e69ade292279a6b78a4010e34d6ec2713dd35bb0
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2369077131428) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21d801a6aa8f38a6b749d000001a5e4800056e97920008000d274f38800349d3ce374d4f7000000032010000978c80400226b749d
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c4f74a993c0438d2a64f9c4e34a993c043dd2a64f89e601a5518879d6e954621d95ba6aaa27656e9aaa21e601a551a279d6e9546
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2368138025642) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045972603868) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x26b7ba6a34d6e978d2fadd201a40018000), (unpackWindows 7 3 5 0x113cc8799e719c4e021c0020000), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2369077131428) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2368138025642) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045972603868) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 7711504637
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11375b32e2b33aeebbb0011235b32e087aad999ac0008b63927087a80039acacce01aeec00020d7138c00080000e30f59800038c000035c46000000000180010e0000602b338000180000195c4600002657138c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x10f75b1d5c87aaeeb64e010e35b1d5c000332b8920008b665694000006b89221ea01ad938f598d7759d0008000d674f59800359d0000000c804043b32bac43d6635b0f90f59dd6c3e40000b88c804f59dd7759d
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119834308) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b3375dc6bbe5711ae375b06b6332b5dd601ac0018000), (unpackWindows 5 3 5 0x10f53d66021c0020000), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119834308) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16671504637
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc3c0f3f03c0c3f00ff0000c03030fc0c0003c
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff03ffc3fff3f3fc00ff033fc3cff00ffc
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20cfc8f3f2fcfcbf0fd03f0400fd3c3f403f2
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff3cefffc833ce3cf380f3f
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 21791504637
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf38d52abb49c6e9aa6aa0f388d2abb421e69536290002352f38c21e6000e29271b8069aa83ce20000e30000352f18000080000e327138000180000000006000438000180000034bc6000020d2f38c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e34a9b3c043d52a6cf21e601a551800000697920000a6a5e48879a6a95463ce234d5374f38800349d0008953527400025e3201010ea6a66f000000032010008000d274f38d5354dd
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119825852) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xaa6a34d5a978d2f4a9b54a869526a9535201a40018000), (unpackWindows 5 3 5 0x10f33ce2021c0020000), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119825852) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1343504637
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21d801a6ab0ec60069aac3b2a000e2900020d2f38c21e6000e2918ca80038a43ce20000e300000d2f18000080000e327138000180000000006000438000180ac4e0000601958800038c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1834ad95d8c60d2b657010e34ad93ceca80695c6632a01a57188760d2b657000001a5e48f38800349d6562000d27400025e3201010e01a66f000000032010008000d27487980695c6
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418094764) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a5e01a40018000), (unpackWindows 11 3 5 0xc654eca90f3656279c58c61d8c21d8021c0020000), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418094764) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2623504637
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3f03c0c3f0f0fc03fc0003c000c03030fc0c0f03c
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc13fff3fffc003040ffc0cff0f3fcfcff03ffc
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc8cffdf3ff403f230ff7c3fd3c3f7f0fd00ff40ffd
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3fe3ffcbfff20cffbf3fe
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 7743504637
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dae49c3d66b6b92700020d7138c3d660000e30f79800038c000995c4e300000d71180000195c4602b338000180000000006000438000180bcce0000600002000038c
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44e56dcb8acd395b72e2b348d6dcb8bccedcaeed00448d6dcb8bcd235b72e2b33806bbb4bcce01aeed087aadb99ac21ea000e6b267b80039ac99eeb6e66b2b33b72bbb4
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063454958748) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22db95a53d66b6e5694f59800359d0000b88c804002000359d3de6000d674f59e56d3e43de795b4f90f598d6d3e4010e01aeb10043b72bac43de635b4f900000003201
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaccf95b5d7ef33e56d75f010f95b5d5eb338d6d75fbcce35b5d7c87ab72b6ce99eedcadb3887a806b6ce000001ae248000372b89299ee01adb380438d6d757
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063455004069) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3244014623928) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2db9cae235c72b68d6d6e5601ac0018000), (unpackWindows 9 3 5 0x4cf721ea7bccf59de67acce021c0020000), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063454958748) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063455004069) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3244014623928) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 9023504637
noncomputable def c738tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x834c4e30002000038c3d660000e30f79800038cbcce00006000000d31180000000006000438000180acce00006000003131180
noncomputable def c738tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe38069bac99ee95b2691c7ba5799a499ee95e669087aa56c9a421ea000e691c7b80039a499ee000e691c7ba56c9a4
noncomputable def c738tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588452748) c738tlll c738tllr
noncomputable def c738tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf59b12bcb03d6634af2c0f798d2bcb0001cc4af2c2f33af29bac038eb626eb2f33ad89bac038ebca6eb00070d2bcb0
noncomputable def c738tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf79b12b3e4001c34acf90f798d2b3e4001cc4acf900438069ac4001d94af2c0f59e52bcb03de794af2c0043ad89ac4
noncomputable def c738tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063458618544) c738tlrl c738tlrr
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3243640265644) c738tll c738tlr
noncomputable def c738trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de695b1274f79800349d000895b1274007256c49d000095b1c44002000349d3de794acf9000000032010000988c804f59800349d
noncomputable def c738trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d898ba99ee95e533400000698920000b62624887aa5794cd000095e5ce5c7ba56c4cd99ee95b1335c7ba5794cd
noncomputable def c738trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39241529) c738trll c738trlr
noncomputable def c738trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f33af295de038eb62577af33ad895de038ebca577a67bad895ce71ee01a573a67b80695ce71eeb625738043af295d6
noncomputable def c738trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f33b12b65f038e34ad97ef338d2b65f038ec4ad97cf79e52b61f3de6c4ad87c002652b61f001d94ad87c0438d2b657
noncomputable def c738trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1930606111) c738trrl c738trrr
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582639588814) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1985131492) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4af2c4c4698a56cca56c4ac695af295b1201a40018000), (unpackWindows 11 3 5 0x133ddc7b90f53de67acc0075e67038e021c0020000), c738t⟩
theorem c738tlll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlll.values = true := by
  decide +kernel
theorem c738tllr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllr.values = true := by
  decide +kernel
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588452748) c738tlll c738tllr (by decide +kernel) c738tlll_closed c738tllr_closed
theorem c738tlrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrl.values = true := by
  decide +kernel
theorem c738tlrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrr.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063458618544) c738tlrl c738tlrr (by decide +kernel) c738tlrl_closed c738tlrr_closed
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3243640265644) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trll.values = true := by
  decide +kernel
theorem c738trlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlr.values = true := by
  decide +kernel
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39241529) c738trll c738trlr (by decide +kernel) c738trll_closed c738trlr_closed
theorem c738trrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrl.values = true := by
  decide +kernel
theorem c738trrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrr.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1930606111) c738trrl c738trrr (by decide +kernel) c738trrl_closed c738trrr_closed
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582639588814) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1985131492) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14143504637
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 16703504637
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f03cfc0f00ff0000c03030fc0c0003c
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff00ffc0fff0f3fcfc3f003fc0cff3f3fc
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c740tll c740tlr
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffffffe0fff8fffe03ffcf3fe00fc833fe3c3f400c103f0400fdfc3f7f3fe
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 20543504637
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 21823504637
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d2f38c0008d4bce30002000038c3ce20000e32f58800038cac4e00006000000d2f1800000000060004380001809c4e0000600000352f180
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ce2d4aeed2b1bada9aac3ce234aeed2f588d2bbb49c6e01a6ab2b1b8069aac8dea000e290879a56d8a48dea95b629271bada9aac
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582370736292) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f58a56d4dd000001a5e4af58800349d000895b5274f38a56d4dd0000978c804002000349d010e01a66f0043ada99bc0000000c804f38800349d
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac6ed4adb5e71b8d2b6d7ac6e34adb5e71bb52b6d78deab6a57180438d2b6cf21e601a571a37a80695c621e6b6a5718043b52b6cf
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47880082) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3253627698100) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x352f1a5e95b5a958d2b5b5201a40018000), (unpackWindows 9 3 5 0x56379c6f1bd4879deb13ce2021c0020000), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582370736292) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47880082) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3253627698100) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 1311664637
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc833ce003f400c103f04f0fd0c3f0003c3c0f3f030000c0303000fc003fc
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 3871664637
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf380f0f3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 7711664637
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x256634a8f900020069ac40008aca6b10043dd2acb0acce9ba6ea00438d2acb000089530ef004aa5599a400009531e4004a80039a400080000e300000000180010e0000602b33800018025660000e32b338069ba8
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25d2a657012a9ba55380020d2a6570000aca6248002255949d000001a624804a806954e256634dd274002000349d2566000d2740000d312010000000c804000298f201000194c4804959dd3749d
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642597954532) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9566e9b8d374a9974a86952b294dd201a40018000), (unpackWindows 4 3 5 0x12a4acc0020000), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642597954532) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 10271664637
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x24e354a8f70002254c9bc24e234a8f7000200699bc012634aaec0049d52abb00008aba66f27138069aa80126000e290049a5578a400080000e300000000180010e0000602713800018024e20000e32713a6a9aa8
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2552a64f01269aa55180020d2a64f00009531e4800000697920000aba5e48049806954624e354d5274938800349d24e234d5274000298f201000034bc8040005d2f2010008000d27400225574cd
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x955ea9a8d354a9954a86952ae94d5201a40018000), (unpackWindows 4 3 5 0x12649c40020000), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 14111664637
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c5a9adeaa0046a6b7aa83c5a9adeaa0f168069aa80126000e2900468069aa89c5a01a6aa0f1380038a489e20000e30938800038c9c4e00006000000000180010e0000600f13800018000080000e3271380038a4
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf13d6f58dc9c4e34d63700498d358dc24e37adcf50938a6b73d489e37adcf50f138d358dc24e201a4f500025eb79bc89e201a4f5000200699bc3c5b7adeaa2716deb7aa800089ade6f2278a6b73d4
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19024018088) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26b779224e35bd6ed4000006979200095bd6ed62788d35bb524e234d6ed6278d6f5bb524e2000d274002000349d89e2000d2740000d2f20101275bd6370000000320100015bbc8040020d35bb5
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x256ea6cf24e35ba9a7c0020d2a6cf24e234a9a7c049deb754689e234a9a7e278d6ea69f3c4f7add51a713a6b754601269add51804980695463c4e01a551a71380695463c4e9add51a713deb7546
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99317650) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685385267420) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add35bd6f51a6a01a40018000), (unpackWindows 7 3 5 0x24c938c4f19c4e789c0020000), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19024018088) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99317650) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685385267420) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 16671664637
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x93880699d48ce201a675000226b79bc9c66000e29000200699bc00097ade6f0938800038c8ce20000e32713800018000000000600043800018000080000e3004980038a4
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x938800349d8ce2000d27400056ef2010000000c8040000d2f2010008000d2767198d358dc01275bd6372338deb79d48ce29ade750938deb79d4012634d6372719d6f58dc
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633682491860) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2716a6b7aaa011b7adeaaa7168069aaa00017adde480468069aaa011a9adeaaa338d6f5bb5000001a5e4800256f5bb524e234d6ed63388d35bb524e35bd6ed400026b7792
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x24e35ba9b3e338d6ea6cf24e234a9b3e3388d2a6cf00095ba9b3c049deb75469c677add518049a6b7546012601a551a71980695469c669add5180020d2a6cf
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686198708906) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 550722485) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add35bd6f51a6a01a40018000), (unpackWindows 6 3 5 0x271980938ce249c40020000), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633682491860) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686198708906) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 550722485) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1343664637
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fcf3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 2623664637
noncomputable def c750tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9ceb3000039a49d6730000038c012b30000038c03ab3000039a42566700000180000040000038c00000000001800008700000180ace6700000180756730000038c
noncomputable def c750tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x400069ac49ceb3ca6f99a4aceb3ca6f99a400095ca6f99a4aceb31a6f99a4000951a6f99a400095000039a403ab31a6f99a49ceb31a6f99a403ab3ca6f99a4
noncomputable def c750tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3042017961589156) c750tlll c750tllr
noncomputable def c750tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x12b300d37ae40000e00d37ae47567300d37ae49d67300d37ae4001d54df299dcace754df299dc001d5000699dcace75000699dc25675000699dc256754df299dc
noncomputable def c750tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x756730000349d000001a6f971100000ca6f9711000040000349d00000000032010000000d3120175673be537ae49d673be537ae4012b3be537ae400000be531201
noncomputable def c750tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 63322684132) c750tlrl c750tlrr
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18487614148) c750tll c750tlr
noncomputable def c750trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe1a6f94d503aac4df29bad9ceac4df29badaceac4df29bad9ceac00069badaceac00069bad012b30000349d0008c00069bad03aac00069bad0008c4df29bad
noncomputable def c750trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xace7500d37cb200000000698920000400d37cb2001d500d37cb275673ca6f94d59d673ca6f94d59d6731a6f94d5012b31a6f94d50000eca6f94d5012b3ca6f94d5
noncomputable def c750trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2065377201722581) c750trll c750trlr
noncomputable def c750trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3ab34df295ce9ceb3000695ceaceb3000695ce00095000695ce25675be537cb2000004df298ba00004be537cb2001d5be537cb2ace75be537cb203ab3000695ce
noncomputable def c750trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4be52b657ace75be52b64f25675be52b64f0000400d2b657ace7500d2b64f2567500d2b64faceb34df295ce000954df295ce001d500d2b64f001d5be52b64f
noncomputable def c750trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760544292607438) c750trrl c750trrr
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 658010478443698) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2769064199992477) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xca6f91a6f9be53700d374df29000690000300000), (unpackWindows 13 4 5 0x25675ace75001d500095aceb39ceb303ab3012b39d673756730000e0000400000), c750t⟩
theorem c750tlll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlll.values = true := by
  decide +kernel
theorem c750tllr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tllr.values = true := by
  decide +kernel
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3042017961589156) c750tlll c750tllr (by decide +kernel) c750tlll_closed c750tllr_closed
theorem c750tlrl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlrl.values = true := by
  decide +kernel
theorem c750tlrr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlrr.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 63322684132) c750tlrl c750tlrr (by decide +kernel) c750tlrl_closed c750tlrr_closed
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18487614148) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trll.values = true := by
  decide +kernel
theorem c750trlr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trlr.values = true := by
  decide +kernel
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2065377201722581) c750trll c750trlr (by decide +kernel) c750trll_closed c750trlr_closed
theorem c750trrl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trrl.values = true := by
  decide +kernel
theorem c750trrr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trrr.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760544292607438) c750trrl c750trrr (by decide +kernel) c750trrl_closed c750trrr_closed
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 658010478443698) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 3) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2769064199992477) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 7743664637
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a7c8003aac012eb6eeab0f9aadae49c0000b6ba24097aadae49c012e000eab0002000038c25ea0000e32f538000180000000006000438000180cd4e0000600f9a800038c
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b6b8f10002006bbcc010fb5b76e2f54ed6ddb8cd53b5b76e00438d6ddb8bd5235b76e2f53b76bcb4bd4e01af2d3353806bcb4cd4eddaf2d33548d6ddb8
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2919686191788) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dbb59d25eab6ed69497a800359d0001b5cc804002000359d3e6a000d67400000032010000d74480497aed6d3ec25ea35b4fb0f9a8d6d3ec3e6bb5b4fb00000d73201
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd4fb5b5d9f353ed6d7670009b5b5d7ef538d6d767cd4e35b5d9c04bb76b6d6a9f2ddadb5804b806b6d6000001ae648000376b992a9f201adb580020d6d75f
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072313382309) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 594983884) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b76b6bb6b68d6d6ed601ac0018000), (unpackWindows 8 3 5 0xa9f2025cf9a92f5cd4f7a9c0020000), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2919686191788) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072313382309) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 594983884) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 14143664637
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fcfcff003fc3c3f3f0fc0cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcff80fff0fffc03f20cff8f0fd03f0400fdfc3f4f3fe
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 16703664637
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fff3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 20543664637
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 21823664637
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d9ba56d9a49e6e95b669279b80039a4012a000e691d9b80039a4012a95b6690002000038c25660000e32b338000180000000006000438000180bcce0000603379800038c
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcde6d4af2d00020069ac4cde634af2d0007352bcb42566d4af2d2f3cada9bac001c34af2d00ecada9bacacf201a6eb2f3c8069bacacf2b6a6eb09598d2bcb4
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63485418412) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2da98ba012a01a573b379a56d4e5001c95b5394959a56d4e5000001a6248002000349d2566000d27400035312010000000c8040000d31201000095b5c47379800349d
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacf2d4adb7ef3cb52b6dfacf234adb7ef3c8d2b6df03b2d4adb7c0020d2b6d70008d4adb5dd9bada95ce9e6e01a573804aada95ce9e6eb6a57380ec8d2b6df
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034606970318) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584751812) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 11 3 5 0x179e6b3c81d99e6eecdc04ae6f3256600380020000), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63485418412) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034606970318) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584751812) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23103664637
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x24ee01a6ab2f5b8069aac0126000e29277a80038a4adea000e290002000038c24e20000e327138000180000000006000438000180ac4e0000602f58800038c
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x200699bc000895b66f0049adabbb49deab6aeed2b7aadabbb4012634aeed277a8d2bbb4bd6e95b6ab093bb56daacbd6ed5b6ab2b7a8d2bbb4
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634486446764) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9dea01a571ab7a80695c6000095b5e48000356d792012601a5718938800349dbd62000d2740002daf2010000000c8040000d2f2010008000d2740000069792
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93badab6d7bd6eb6adb5c0022dab6cf24ee34adb5ef5b8d2b6d79dead5b577ab7ab56d5de9dea95b577ab7aa56d5de0126d5b57780020d2b6cf
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19769251294) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592894396) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b52b6adab1a5601a40018000), (unpackWindows 9 3 5 0x5eb724ef5bd677a8093bd6249c40020000), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634486446764) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19769251294) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592894396) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c757M : Machine 4 := unpackMachine4 70384637
noncomputable def c757tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0c0f3303c3c0f3f030000c030303c0c0003c
noncomputable def c757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0304c3fc0030403fc303f030fccc3f303fc
noncomputable def c757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c757tll c757tlr
noncomputable def c757trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3b03f230fc8f0fdc03f430fdcc3f403f2
noncomputable def c757trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c0fc330f3833ceccf3b0fc3
noncomputable def c757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c757trl c757trr
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c757t⟩
theorem c757tll_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tll.values = true := by
  decide +kernel
theorem c757tlr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tlr.values = true := by
  decide +kernel
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c757tll c757tlr (by decide +kernel) c757tll_closed c757tlr_closed
theorem c757trl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757trl.values = true := by
  decide +kernel
theorem c757trr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757trr.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c757trl c757trr (by decide +kernel) c757trl_closed c757trr_closed
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 76784637
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003f700fd0030703fc30ff300c1cc3f0f03c0c3f3f030000c03030000f003fc
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0f00c303f0ccfc3ccf38c0ce0cf38c3f200fcb03f2c003800c3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 86384637
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c759tll c759tlr
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff383f23ff7ffd0f3bcfd03f4cfdfff3cfc0ff0ffc03043fd
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 89584637
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c760tll c760tlr
noncomputable def c760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trl.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trr.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 92784637
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 102384637
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe33f7cfdfff00c103f43f2
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 105584637
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0c3f20ff8ffef3f4ffd03040fd33f7ffd
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 118384637
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0c3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 121584637
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c30fc83fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 124784637
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe33f7cfdfff00c103f43f2
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 198384637
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380fc3003f430fd00fc8303c003f0f030000c03030000f000c1
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 201584637
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383c303c83f2033803d03f403c00c0c3003043fd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 214384637
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303383ce0ff40c103f43f200f0cf03fc033000c0c303cc033c
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 217584637
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 230384637
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffc00f0c3c00c0c30f0c3c3c
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff83f203f4cfdf3f40fe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 233584637
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c33ff43f203f8c3d03f403c00c0c300304cfd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 246384637
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0c0fe0ff8ffe33f7cfd03043c103f43f2
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 249584637
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c303f83fe3ff8ffdfff7cfd03f4cfd0ff43f2
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 2819184637
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03c83f20f0c03d03f403c00c0c3003043fd
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 7939184637
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf0ff40c103f43f200f0cf03fc033000c0c303cc033c
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 387184637
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20f0c0fd0cf00c10ff4cf03fc033000c0c303cc003c
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 454384637
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x726a000e6b00e4806bac4ab18000e6b00020d71b986318000e6b135600039acab260001230002000048c632600012319348000180000000006000448000180acd20000601359800048c
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c9a806b64e000035c4c0eac6006b64e000001ae2498c6006b64e4d5801ad9398c980035a5ab26000d6940002e377110000000c8040002e262010008000d69535980035a5
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1893143772) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ae201ac0018000), (unpackWindows 11 3 5 0xe4d5359d59363260039356558c631807240020000), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1893143772) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 460784637
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x122c00cf6d51048b00001b1c0001033d5848122db0000d73c48b6c00000c00000400000b0c0000000000c00010b000003006d72c00000c00b6d700000b0c
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x124001de718400003d5852110001000033cb4b6d70000cf2d0004833d52e1000000000c4016d070000785e124120001cb846d04800072e1000003d520401
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 321177654518136) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xcf5449060c000007024906000003039b41800000c0e0124001e149c50490007852712db4001de7184048b0000cf6d4122c00033db4b6d000785271
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b4180001de3348b6c00cf417800000cf5480349060000778cd04900000d83e4904800cf40b9b4120033d02e01240000360f8b6d00000d83e
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77312806958) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 286491506351201) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x33d50033c00070000c0000), (unpackWindows 14 3 6 0x48b6db41849060b6d76d049241200048b6d04124004904122c048b000100000), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 321177654518136) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77312806958) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 286491506351201) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 470384637
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c033000c0c30f0c0f30
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c3fc3ff000f3c3c
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f7ffcf3f03fc3ff0301
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff383f20ff4ffdfff43ce
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 473584637
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 476784637
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3320fc8ffdfff403233f7cfd03043c103f43fd
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c33c3bf0e303bc0e0c383ce
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 486384637
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c30fc83fe3ff80fd33f40c1fff03010f07cfd
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 489584637
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcf0f00fcf3f03f000f3c3000c0c3003c0c3c
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0c3fefff43f23ff8cfdf3f43c10c040c103f4ffd
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 502384637
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c30fc83fe3ff80fd33f40c1fff03010f07cfd
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 505584637
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f000f3c3000c0c3003c3c3c
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0c3fefff43f23ffbcfd0ff40fd03043c133f4ffd
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 508784637
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f00fc33f03f000f3c3000c0c3003c0c3c
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c30fc83fe3ff80fd33f40c1fff03010f07cfd
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 710384637
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fc303f3303cfc0f000fcfc0c0003c000c030303c0c0303c
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd0c3f400c1c030400fdccff0f3fc3c3f3f0fc0cff3f3fc
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3ce0cf3803cec0f38c3cec0fc8c3f23c3f7f0fd00fcbc3f2
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 716784637
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff0f3fc3c3f3f0fc0cff0003c0c0f0f030000c03030fc0c3f03c
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f2fc3f4003200fc830fdcc3f400fd0030700c1c03f4f0fd
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3b33cec0f38c3cef0f38c0cef033800ce0003b000ec033803ce
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3fcf3800f3c03cccff3
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 726384637
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cf0f3c00f0ff0ffc3c3c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3bfce0fc8ffdfff43cef3f40fd33f7ffcf3f0ffc03043fd
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 729584637
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 732784637
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3f3cf0f033c3cf0cfc
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe00c83320fc8ffd33f7cfd0ff7ffd
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3bfce03cff0ef03830e3c383ce
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 742384637
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff003c00c0c30f0c3c3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f203f4cfdf3f43fe
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 745584637
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc00f3c3c00c0c30f0c0cfc
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefffbffd33f7cfd3ff43f2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 758384637
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 761584637
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 764784637
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff003c00c0c30f0c3c3c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f203f4cfdf3f43fe
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 774384637
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fc303f3303c3c0f000fcfc0c0003c000c030303c0c0303c
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f400fdc03f430fd30ff000c1cc3f003fcc0ff300c1
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3803cec0f38c3ce00fcb03f20cff733fd3cff4c3f2
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf0ff333fcc3ff30ff3b3fce03f3b0fce33f380ff3
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 790384637
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3f20f383fd03f4cfd3ff433c3fc003c3cc003030c033033c00c1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 793584637
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 806384637
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff003c00c0c30f0c3c3c
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8ffd03f4cfdf3f43f2
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 822384637
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe33f7cfd03043c103f4ffd
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 825584637
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 838384637
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fccc0f000fcc03f0003c000c030303c0c0303c
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb30fd00fcb00fd0030700c1003f430fd
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38c3cef0fc803cec0f3bc3ce
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 870384637
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff003c00c0c30f0c3c3c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff83f203f4cfdf3f4cfe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 873584637
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f3fff43f233fbc3d03f403c00c0c300307cfd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 886384637
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfe0ff8ffe33f7cfd03043c103f43f2
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 3459184637
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff233c83f20fcc3fd03f70fd030403030c003cc0f73fd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1030384637
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9b18000e2b2b3600038ac011235bea72b38800048c0008b79d2318c600038ac632200012300002de71800008000123191480001800000000060004480001809c5200006026c8800048c
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1359806b646000035bce0e6c6006b646000001ade498c6006b646acd801ad9198c880035a59b22000d6940003ce3201226a01ae6f000000032010008000d696b3880035a5
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329695045804) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd6f00d6b79c0018000), (unpackWindows 11 3 5 0x44d5359d6719b22c646b364d8c631802240020000), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329695045804) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1036784637
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10b0cf4e1242e164000354f2165500000b0c00010f4c92c31c2e10000191c2e16400000c0000003d3243000000000000c00010b000003006552c00000c00000400000b0c
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x132431004b70b0001e17c65c2c000785f000000000c40110b7001df2db1c2dc0077cb6c10b4001df6d61c2d00077db588594001df6d62165c0077cb6c
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73534138472780) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6505800003039c2e10000cf654163000001c08b41600000c0e65c2c77db7104b8591df6dc418595400033cb4010b1df6dc412dc2c77db710442e10000cf65
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6505800077ccd970b0033d0860000033d3240cb4160001df332e16400cf4158010b0033d08610b40000358f9c2d00000d63e85940000358f8b70b0033d086
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3396370) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179922221) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1df0cf4c00cf3d32400070000c0000), (unpackWindows 17 3 6 0x1c2e110b86165c70b7042dc2e16594162d05a165585941c2d010b41970b2dc2c010b000100000), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73534138472780) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3396370) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179922221) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1046384637
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff383f20ff4ffdfff43ce
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1049584637
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1052784637
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd00c8332f3f43fd0f040fd33f4ffd
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfceff380f33c3bf0e303bc0e0c383ce
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1062384637
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1065584637
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ffbcfd3ff40fd03043c133f7ffd
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1078384637
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1081584637
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c3000c0c300fc3c3c
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1084784637
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1094384637
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b3600038ac2566000e2b18c600038acace200012300020d6fa9c9b18000e2b0002000048c6322000123191480001800000000060004480001809c5200006026c8800048c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x256601ad9180000d6f383631801ad91a6c6006b646acd801ad91a6c880035a5ace2000d69400200035a50000000c8040002de72016322000d694000006b792
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19998882236) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ade01ac0018000), (unpackWindows 10 3 5 0x4a92b3ace336458c8d66c9b18c6300020000), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19998882236) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 1100784637
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x200037ad0000000c8040003e69201cc34001ffd09fc8003abc013e01bf33350d0007ff486be0003270002000058cfe6a00016333558000180000000006000458000180d7f200006000020df3fa4
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x350b0007eb3000037cd20f30b0007eb3cc3401be1fa1a80003b3e27f201be15b50d006f87e000001be64b30b000060ed42c000183a1af80037e5fe6003f75661a800fdd5985980000e0bf980003b3e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4370800326573) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf300de001c0018000), (unpackWindows 12 3 5 0x86be027f50d661a27f3a85b30b7f3586a1fcc00020000), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4370800326573) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1110384637
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f7ffcf3f03fc3ff00c1
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff383f20ff4ffdfff43ce
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 1113584637
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d0c040c10f07f3d
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce3f3bfce0338ccefff40f20fcbcce
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1116784637
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd00c8332f3f43fd0f040fd33f4ffd
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfceff380f33c3bf0e303bc0e0c383ce
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1126384637
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe33f7cfd03043c103f43f2
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1129584637
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffef3f4ffd0f040fd33f7ffd
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1142384637
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f20ff8ffe03f4cfdfff00c10f07cfd
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1145584637
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff83fd3ff4cfd0f040fdf3f7ffd
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1148784637
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe33f7cfd03043c103f43f2
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091
