import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def c0M : Machine 4 := unpackMachine4 1039533267
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c433103c400c00000c033000cc
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cccf20f3403230c800e
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 7743533267
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f103340320c30031000030000300f1
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe033cc3e3cc80f20fc8f3e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 3586733287
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0f34c3233c80310cc400c00000c003300cd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 16386733287
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc733100c703130c700c03330c000000c000330cc
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03ff0c8cf2f3cb3cd3f34ccd03370cd0f34c32
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 17666733287
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0f34c3233c80310cc400c00000c003300cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1157933287
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4031000000cc033031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef3380f203370cd30cb0f2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1161133287
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef3380f203370cd30cb0f2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1193133287
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f0c43f1cfc4031c0c400c0003000c030c31
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00cc0f2c3c8cfef334c3203370cd3337c32
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1196333287
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f13fc7ff100c7031000000cc0303f1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3e33fbcfef0c80f23337ccd30cb0f2
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1039533367
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10c3403103303cc0cc4fc00030cc000000c00f0030c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0eccccf3233c8c320f340320cc8ff2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1167533367
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f103343cd03303cc000000c0c30031
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33fc8c0e0cc8f3233c8f0e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1071533367
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c803103c40cd33303cc000000c0c30fcc
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33cfbc333cc8c3e0cfbf33
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 252333487
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff8c0333f83f2f0f83fec0c83f10334031000003c33c4c32
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1173933487
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3330c8031033403c00003000cf0f32
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1295533567
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef3380f2c334c32c3cbff1cfc4ff1c0c400000f00310fc40cd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2575533567
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef3380f2c334c32c3cbff1cfc4ff1c0c400000f00310fc40cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 7695533567
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c0cd30c80f200c43f10000c0000f000d
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8975533567
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd0fc4c313cc40cdcff30fc0ff303c000003c03f0031
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3cfceffc8ccec03fcf20fc80f230cbc3233c8ff2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10255533567
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c80f233383f1000003c00c40cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14095533567
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40310000c0000f3031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3c8ccef338c32c0340cdc3340f2
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15375533567
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c43fccff0031c0f00fc000300000f30fc
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd3fc7ff1f0c43f1cfc4c0d
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f233cbcf230cbc32cf34fcdff340f2
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffff3b03fc3ffcce3fcbff23338fce
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16655533567
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef3380f2c334c32c3cbff1cfc4ff1c0c400000f00310fc40cd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 20495533567
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc430d0ff00310cc4fc000f0cc000000c00f000fc
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffccce3f3b03f33c83f20f34c3203c8ff2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 23055533567
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320fc40cd0f343fc000003c03f0031
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccce33c83f23fc8fce
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1327533567
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccdf0c403130c43f10ff00fcc3f003c0003000c0f33fc
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccf33f8ff2ffc8ffef3c80f233c8c323f37fcdf0c83f2
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2607533567
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3f80f2c334c32c3cbff1cfc4ff1c0c400000f00310fc40cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 7727533567
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c80fe33f83f10334c3c000003c00c4c32
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 9007533567
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c343f13034c31cff00313cc70fcc0f00fccf00000c0030c000f03fc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccfe3fcbff23ffbcf203c8cf230c8ccd0f34fcdf0c83f2
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 14127533567
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fcc3f003c0003000f00303c
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0fc4c0df034c31cff3ffc00c7c31
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c80f233cbfcdf3343cd3f34c32
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3ffcfe3fcbff233f8ffe
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 15407533567
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340cd33343f130c7c31f0373fcc3f03fcc0f0000c00003c03f0031
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8ff2ffc8ffef3c80f233c8c323f37fcdf0c83f2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 16687533567
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa36ba67002a9ae99c160ae9ad90580036b647e200dad91f8aba6b646e4a6ba571b90dae95c76436ba571d90000d1c0000000801b90000d1c00a0003c91d929ae95c
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1d7e96627515bad791f5d7cd66275005a5981b5b7cd662756dfa5989d5f7401e44d15b0079154000024a150003d11404002944501000ae72854014d6606d
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1b7e9ad78a75fa6b5e29b7cdad78a00536b9e080169ae78275f36b5e28002ba512a00500f6d1801400090a7530001c09b5400070200000f44a8016ba5b46
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x56e9adfa77dda6b7e9c56cdadfa77dd0004cdc56c00153f7dd36b7e9dd7c035dae6dfae976b9f76ba59927dd00d664856eba59926df00d76b9d7eba5dae
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23286995346) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135135618173) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0xa6b36bae900f00d000), (unpackWindows 6 2 6 0x75f6df7dd15b005000), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23286995346) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135135618173) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 20527533567
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f103343fc000003c33f0ffc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe0fc8cfe0ffbc3f
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21807533567
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33373fc00c43f103f30fc000003cc0f03fc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccfe3ffbc3f33c83f23f34c3203c8ff2
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 23087533567
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c80f233f83f1000003c00c40cd
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 527533587
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38f32303b00330c80f1033433c000003c00c4332
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 549933587
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf00fc03303cc00f03f000303c000003000cc030c0
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc43fccff0031ccf00fc00f303c0cf30fc
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f323f34c32f0c80cd333430d03c4c0d3c343cd
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0cf3e030ccc3ffc8c3e33cbcf23fc833e
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 559533587
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0c0c33cf8f3230fbc0330c80f1033433c000003c00c4332
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 2319549207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f33c800e03380cd0f3403100000c00cc4c32
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 15119549207
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc70c00000c000300cc0
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c373f103c70f10fc400d
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230c80f233c8fcdc3343cdcf34032
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fccce30380cec338033
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2447549207
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f10000031c0c73f1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce00cc00e30c80f2c3c8cce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15247549207
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc70310000c0000c40f1
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdffc400dc0370cd
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c40tll c40tlr
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ffccec338cce00ccc0ef3c800ec3c803230c80f233c80ce
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 431549587
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c03e0cf8f0330c8031033403c00003000cf0f32
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1071549327
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3330c803103340cc00003000f30f32
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1071549367
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc80f10334c320f30fcc00000cc3330031
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf330cfc3330f833e3cf8f33
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 8943549207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f8c323cc80310000300033433e
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 11301957207
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003c03f00cc00003c00fc03cc0
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f3430d0cc40f13034f0d
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c45tll c45tlr
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033f3f3c3cc3f3003f3333cfb0333fc83323cc8cf230f80f3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 11429957207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c80cd3034f0d0f37fc000c7f000003c00f3000f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c00fc3cf3f30c3cf3ec0ccff23cc8cf230fb333
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 11493957207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c323034f0d0337fc000c7f000003c00f3000f1
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cfcfccff3003f333c3ccf3e3cc8c3ec0cccf3
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 15106757247
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d0cc73313cc4c0c00c40c00000c00c303031
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcf200cc03f3f34c32c3343cdcf34cf2
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 15106757447
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd003700d3cc4331ccc7f31c0c4c3c00c40c00000c00c303c31
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff00cccf2f3c803f30c8fcdff343cd3337ccdcf37c32
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 15106757467
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d0334f310cc73310034c3c00c40c00000c00c303031
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03ff3c8033c0fcc32f0cb3cd33343cd3f34cf2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 15241157207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdcfc4ff1ffc70310000c0000c43f1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cc0f203370cd30cb0f2
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 15247557207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034ff1ffc400dc0c43f10000c0000c73f1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33803300ff0f2c334c3203c8cce
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15276357207
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdffc400dc0343f1cfc40310000c00c0c4ff1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fccfef3f803303cb0f2f334c32f0cbc3e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 19093957207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff30338c323cc8031000030003343ce
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 23045957247
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccef3380f2c334c32c3cbff1cfc4ff1c0c4000c0300310fc40cd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 23113157207
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034ff1ffc43f10000031c0c73f1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcce000f0f2c334c3203c8cce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 23753157207
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdcfc4ff1ffc70310000c0000c43f1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cc0f203370cd30cb0f2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 23055557207
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c80f233c80cd00000310fc43cd
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3338fce00fc0ff
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 23077957227
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ccff330ccf3303ccc033c0c000300000300cc
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337ff103370cd0fc73f1c0c4c31f0c4ff1
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f233cbcf230cbc32cf34fcdff340f2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3ffbffeffc8cfef3f803f
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 23077957247
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfef3f80f2c334c32c3cbff1cfc4ff1c0c4000f0300310fc40cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 23077957327
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc0cd30c80f2f030031000000c30303f1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 23077957387
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f03c80fe33f83f10337c0c0000c0c00c4c32
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 23077957447
noncomputable def c63tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb1dee73bcc000b1dce73bcc000b106e73bcc000b19ee73bcc000b104e73bcc0000000000100000b100000bcc000b100273bcc000b19ce73bcc
noncomputable def c63tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x504e6fa45000009ce6f61500000dce6f61501637000076150000000002281000000026f281000009ce6f2810000000009615
noncomputable def c63tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24425479012993) c63tllll c63tlllr
noncomputable def c63tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x163706e73c4d016379ce73c4d01637dce73c4d0163700273c4d000059ee6fa4500005dee6fa450163700013c4d0163704e73c4d
noncomputable def c63tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1637def73c4d0163706f73c4d016379ef73c4d016379cf73c4d01637dee73c4d0163700373c4d0163704f73c4d01637dcf73c4d
noncomputable def c63tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24428144966733) c63tllrl c63tllrr
noncomputable def c63tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21590637125) c63tlll c63tllr
noncomputable def c63tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2c6e500000382000b19ef6f55d000b1def6f55d000b1dcf6f55d000b10036f55d000b104f6f55d000b19cf6f55d000b106f6f55d
noncomputable def c63tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb1def737aa000b106f737aa000b19ef737aa000b19cf737aa000b1002737aa000b1003737aa000b104f737aa000b1dcf737aa
noncomputable def c63tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837642) c63tlrll c63tlrlr
noncomputable def c63tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x504e737d2000059ce738be00005dce738be00005000138be01637000137b2000009ce737b200000dce737b20000504e738be
noncomputable def c63tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x163706e7b7e2016379ce7b7e201637dce7b7e2016370027b7e2000059ee737d200005dee737d2016370001b7e20163704e7b7e2
noncomputable def c63tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21590652882) c63tlrrl c63tlrrr
noncomputable def c63tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 79794) c63tlrl c63tlrr
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 760211764573) c63tll c63tlr
noncomputable def c63trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1637def7b7e20163706f7b7e2016379ef7b7e2016379cf7b7e201637dee7b7e2016370037b7e20163704f7b7e201637dcf7b7e2
noncomputable def c63trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xc9ee739bf0000cdce739bf0000c06e739bf0000c04e739bf0000c000009a70162a000139bf000b4002739bf0000c9ce739bf
noncomputable def c63trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781666868005279) c63trlll c63trllr
noncomputable def c63trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x162a0001b9bf000b49ef739bf000b4def739bf000b4dcf739bf000b4003739bf000b404f739bf000b49cf739bf000b406f739bf
noncomputable def c63trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x162a04f7b9bf0162adee7b9bf0162a0037b9bf0162a06e7b9bf0162a04e7b9bf0162a9ce7b9bf0162adce7b9bf0162a9ee7b9bf
noncomputable def c63trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24369647040959) c63trlrl c63trlrr
noncomputable def c63trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55279303103) c63trll c63trlr
noncomputable def c63trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2c6f804e73dcf2c6f800013dcf2c6f800273dcf0162adef7b9bf0162adcf7b9bf0162a06f7b9bf0162a9ef7b9bf2c6f800000dcf
noncomputable def c63trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2c6f8dcf73dcf2c6f804f73dcf2c6f89cf73dcf2c6f8dee73dcf2c6f8dce73dcf2c6f806e73dcf2c6f89ee73dcf2c6f800373dcf
noncomputable def c63trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781721040010703) c63trrll c63trrlr
noncomputable def c63trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2c6f806e7bdcf2c6f89ce7bdcf2c6f8dce7bdcf2c6f80027bdcf2c6f89ef73dcf2c6f8def73dcf2c6f80001bdcf2c6f804e7bdcf
noncomputable def c63trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2c6f8def7bdcf2c6f806f7bdcf2c6f89ef7bdcf2c6f89cf7bdcf2c6f8dee7bdcf2c6f80037bdcf2c6f804f7bdcf2c6f8dcf7bdcf
noncomputable def c63trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781721073597903) c63trrrl c63trrrr
noncomputable def c63trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781718524476879) c63trrl c63trrr
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24372277918143) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24428144998370) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 4 5 0xdef7b9ef7b06f7bdcf7b9cf7b04f7b0037bdee7b9ee7b06e7bdce7b9ce7b04e7b0027b0001bdef739ef7306f73dcf739cf7304f7300373dee739ee7306e73dce739ce7304e73002730001300000), (unpackWindows 4 4 5 0x1637000b10000500000), c63t⟩
theorem c63tllll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tllll.values = true := by
  decide +kernel
theorem c63tlllr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlllr.values = true := by
  decide +kernel
theorem c63tlll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24425479012993) c63tllll c63tlllr (by decide +kernel) c63tllll_closed c63tlllr_closed
theorem c63tllrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tllrl.values = true := by
  decide +kernel
theorem c63tllrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tllrr.values = true := by
  decide +kernel
theorem c63tllr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24428144966733) c63tllrl c63tllrr (by decide +kernel) c63tllrl_closed c63tllrr_closed
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21590637125) c63tlll c63tllr (by decide +kernel) c63tlll_closed c63tllr_closed
theorem c63tlrll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrll.values = true := by
  decide +kernel
theorem c63tlrlr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrlr.values = true := by
  decide +kernel
theorem c63tlrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837642) c63tlrll c63tlrlr (by decide +kernel) c63tlrll_closed c63tlrlr_closed
theorem c63tlrrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrrl.values = true := by
  decide +kernel
theorem c63tlrrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrrr.values = true := by
  decide +kernel
theorem c63tlrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21590652882) c63tlrrl c63tlrrr (by decide +kernel) c63tlrrl_closed c63tlrrr_closed
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 79794) c63tlrl c63tlrr (by decide +kernel) c63tlrl_closed c63tlrr_closed
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 760211764573) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trlll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trlll.values = true := by
  decide +kernel
theorem c63trllr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trllr.values = true := by
  decide +kernel
theorem c63trll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781666868005279) c63trlll c63trllr (by decide +kernel) c63trlll_closed c63trllr_closed
theorem c63trlrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trlrl.values = true := by
  decide +kernel
theorem c63trlrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trlrr.values = true := by
  decide +kernel
theorem c63trlr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24369647040959) c63trlrl c63trlrr (by decide +kernel) c63trlrl_closed c63trlrr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55279303103) c63trll c63trlr (by decide +kernel) c63trll_closed c63trlr_closed
theorem c63trrll_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrll.values = true := by
  decide +kernel
theorem c63trrlr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrlr.values = true := by
  decide +kernel
theorem c63trrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781721040010703) c63trrll c63trrlr (by decide +kernel) c63trrll_closed c63trrlr_closed
theorem c63trrrl_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrrl.values = true := by
  decide +kernel
theorem c63trrrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrrr.values = true := by
  decide +kernel
theorem c63trrr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781721073597903) c63trrrl c63trrrr (by decide +kernel) c63trrrl_closed c63trrrr_closed
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781718524476879) c63trrl c63trrr (by decide +kernel) c63trrl_closed c63trrr_closed
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 3) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24372277918143) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 3) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24428144998370) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 23077957467
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x75f007893456401e2550000092854000f445010009d11404001784a1575f9d77671d7cd5dd9c1599d7767056400153c0000000801d7c0013341593577670000008501
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x179d12a00500f651801400090a7d30001c0995400070200000f44a9f74da647d65d9e991f5d7d7ae2750059e969945657ae27565d36991f5f767a647d
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 349854309) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1f74d5eb9265d9d7ae49d7d79e98a75f00da62856579e98a65d357ae48014d5e16a0059d785a997579df5e65d00d7d79f74035f5e7dd5e77d7856403698a
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x198a75e7af7e29d79ebd988d5e7af15a5e75e9dd9179d7a77e23579ebc02a75e78715a00d5e9c028000f27662000347df88000d1f00a3579e1dd900357a7
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135131425682) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 360307014) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x5e79d735700f00d000), (unpackWindows 6 2 6 0x75f7dd65d159005000), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 349854309) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135131425682) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 360307014) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 23077957527
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe3ff803f33c83f20f34c3203c8ff2
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 23077957547
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80cd33343cdfff00310003c3cf3f03f1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33f8ffe33c83f23fc803f
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 23077957567
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f233f83f10003c3c00c40cd
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 23077957587
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfff00310fc7cfc0003c3c33f0ffc
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fccff0ffc3fe03c83f233f8ffe
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 23145157207
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf034ff1ffc43f10000031c0c73f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfec00f0f2c334c3203c8cfe
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 23785157207
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034ff1ffc400dc0c43f10000c0000c73f1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfe00cf03303cb0f203370cd30c8cfe
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 23087557207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03c8cfe00fc0cd00000310fc4c32
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 23093957247
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f233f83f100003cc00c40cd
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 23093957447
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83cd3f34c320fc40cd00003fc00c4ccd
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ff803f0fc8ff233fb03f
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 24837957207
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc73c000c4c3103030c00003000cc003c0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc83cd03c40cd3334fcd
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30c38f0e030fff233cbcf23fc8c0e
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3f0c03fc0ff33f
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 24869957207
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c0d3c340cdf3000310003c00fc000f1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030f0c300ff0033cc8c3e3cfb303
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 5989207
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e3c3bff2f3c8ff23038f32fccbc323f34c320cc8cf2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 79589227
noncomputable def c77tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310f0000c0000300030030c
noncomputable def c77tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334cf1ccc40f1c3c7cf1
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c77tll c77tlr
noncomputable def c77trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0eccc8f32cf34c320ccbf32
noncomputable def c77trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f003cc38f0efc3b303
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tll.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tlr.values = true := by
  decide +kernel
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trl.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77trr.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 79589247
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c7fcf1f33c43cf1cf3c40cf1c33c4003100003000cc00c4ccf1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c3ccc38f30efcc38c332f0cc80332c03343032c0cc8330e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 79589287
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1003373cf1f33c43cf13f3c40cf1c33c4003100003000cc00c4ccf1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c33cc3bf30e0000fc3320cc3b03320c0c8033230ccb330e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 79589327
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc00c400c0c300cccc000c000030000c003c0
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334cf1f3c40cdccc40f130c7c310cc70f1
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038f32fcc8cf2f0c83320f373cd30cb332
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fc3b0030c3b30e3c3b303
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 79589347
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310f0000c0000300030030c
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334cf1ccc40f1c3c7cf1
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0eccc8f32cf34c320ccbf32
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f003cc38f0efc3b303
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 79589367
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310f0000c0000300030030c
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd33c7cf1ccc40f1c3c40cd
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bf3233c8ff20ccb33200cb03230c8f32
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fc3b0030c3b30e3c3b303
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 79589387
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310f0000c0000300030030c
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370cd3337ccd33c7cf1ccc40f1c3c40cd
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38ff2303bc0e3ccbf3230c8332ccc8cf2
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3c00c3033c3bf0e000f303
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 79589427
noncomputable def c84tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c033003000000c00f000f00
noncomputable def c84tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c3f03fc000f3c3c
noncomputable def c84tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c84tlll c84tllr
noncomputable def c84tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c4ffc33f3cfc0ff3ffc
noncomputable def c84tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d3037cf103c70f133c400d
noncomputable def c84tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c84tlrl c84tlrr
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c84tll c84tlr
noncomputable def c84trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340cdcc34f0dfc370cd
noncomputable def c84trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c84trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c84trll c84trlr
noncomputable def c84trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3830ecc38c0e3fc800ec03bc0e
noncomputable def c84trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f303000f0030c0c0c3
noncomputable def c84trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c84trrl c84trrr
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tlll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlll.values = true := by
  decide +kernel
theorem c84tllr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tllr.values = true := by
  decide +kernel
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c84tlll c84tllr (by decide +kernel) c84tlll_closed c84tllr_closed
theorem c84tlrl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlrl.values = true := by
  decide +kernel
theorem c84tlrr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlrr.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c84tlrl c84tlrr (by decide +kernel) c84tlrl_closed c84tlrr_closed
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trll_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trll.values = true := by
  decide +kernel
theorem c84trlr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trlr.values = true := by
  decide +kernel
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c84trll c84trlr (by decide +kernel) c84trll_closed c84trlr_closed
theorem c84trrl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trrl.values = true := by
  decide +kernel
theorem c84trrr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trrr.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c84trrl c84trrr (by decide +kernel) c84trrl_closed c84trrr_closed
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 79589447
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf10c0c40cf1c33c4003100000003cc00f30031
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33700cd0c337fcf10f3c73cf13f3c400cd
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38030ec0c38c3323c0c80332c0ccbc332
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030f00c33030ff30e0cc3b330e3cc3800c3
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 79589467
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c7fcf1f33c43cf1cf3c40cf1c33c4003100003003cc00c4ccf1
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c3ccc38f30efcc38c332f0cc80332c03343032c0cc8330e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 79589487
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1c00c43031cc0c7003c00000c000000f00031
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdff3c400cdc03373cf1333c7ccf10f3c4fcf1
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ef0cc8030ec0c3b03320c0c8f03200cc8c332
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c30030f00c33030ff30e0cc3b330e3cc383003
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part063
