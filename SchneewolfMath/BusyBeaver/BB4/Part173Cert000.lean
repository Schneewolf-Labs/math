import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c0M : Machine 4 := unpackMachine4 21210277217
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3400203c43f10334cf00fc0f3000c0c3003c0ff0
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc33300fc33f3338fce303830e3c38033
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 730293217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c3803300383cd0008c0e03c4cf03fc033000c0c303cc00cd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 2010301217
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e00cf033f30800e300bc02330b00e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 3290301217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337f3103c70f10cc733100c0c3000c4f31
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f00e3038033330bcc2c008c02f00800e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 4570301217
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e00cf033f30800e300bc02330b00e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 5850301217
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e00cf033f30800e300bc02330b00e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 8410301217
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03ccc20038c0e03c40cd00c0c300cc4002
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 9690301217
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f00e3038033330bcc2c008c02f00800e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 10970301217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e00cf033f30800e300bc02330b00e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 14810301217
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0e00cf033f30800e300bc02330b00e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 16090301217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337f3103c70f10cc733100c0c3030c4f31
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff00e3038033330bcc2c008c02f00800e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 17370301217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0e00cf033f30800e300bc02330b00e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 21210301217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f10334ff000c0c3033c0331
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc0e3308fc20038033
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 22490301217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0fcc0e330800ef038cf1033433100c0c3003c4002
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 23770301217
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0fccc20038c0e03c40cd00c0c300cc4002
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 730309257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc334002c0c40f100c0c3030330f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 730309277
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd000b00203c70f100c0c3030300cd
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 730309297
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd000b00203c70f100c0c3030300cd
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf00ecc08f020038c0e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 730309457
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230080cdc334002f0c40f100c0c3030f30f1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0e00cf033fc0800e0c0b3023c0b00e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 730309477
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0cd000b00203c70f100c0c3030f00cd
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00ecc08f02fc08c0e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 730309497
noncomputable def c20tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14cf2fabb89af3a772ee26bceafabb80533abeaee26bcf2fabb801b20002ec26bc807abb8000000006026b480001809ae6000163014c807abb8
noncomputable def c20tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae7a771770149eafa5dc9ae7cbe9770149f2fa5dc9ae601e9770149807a5dc9af3c772ee014cf1dcbb8052600017726b9eafa5dc
noncomputable def c20tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89365793720) c20tlll c20tllr
noncomputable def c20tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cd77d5f5957358f57d65a4d63d5f59400a0f57d655cd6000f4969358003d259ae7c771770149f1dc5dc0000000ca040030017d65
noncomputable def c20tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x52601e9cb8000000c81600000bea86a6b9807a72e0028ee5f594000019030200297d5f595735bb97d65a4d6ee5f594002800060e
noncomputable def c20tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831959817573) c20tlrl c20tlrr
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88560485852) c20tll c20tlr
noncomputable def c20trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa0f4ee4e5cd77d3b938149f1dc72e5cd63d3b93a9358f4ee4e9ae7a771cb8149e9dc72e0527abe9cba6b9f2fa72e0527cbe9cba6b9f1dc72e
noncomputable def c20trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4d6000120c00069dca520001c77294973580004830028ee3b9380006afaa5200297d3b939735bb8ee4ea4d6ee3b93800072faa52
noncomputable def c20trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831959780942) c20trll c20trlr
noncomputable def c20trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cd6ee5e7ad735df579eba4d77d5e7ac00a5f579eb5cd63d5e7ae9358f579eb5cd6000e7ae93580039eb0028005e7ac00a0f579eb
noncomputable def c20trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x28ee3b3cc00a5f4ecf35cd6ee3b3ce935bb8ecf300283d3b3cd735df4ecf30028ee5e7ad7358f4ecf3a4d63d3b3ce935df4ecf3
noncomputable def c20trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831922330091) c20trrl c20trrr
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805358787) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661247067950) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1c7734ee72fad5f401e9dcbdf571eae005ddc75f4e1e9c00300018000), (unpackWindows 7 3 5 0x50149cd73a4d6b9ac0030000), c20t⟩
theorem c20tlll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlll.values = true := by
  decide +kernel
theorem c20tllr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tllr.values = true := by
  decide +kernel
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89365793720) c20tlll c20tllr (by decide +kernel) c20tlll_closed c20tllr_closed
theorem c20tlrl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlrl.values = true := by
  decide +kernel
theorem c20tlrr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlrr.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831959817573) c20tlrl c20tlrr (by decide +kernel) c20tlrl_closed c20tlrr_closed
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88560485852) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trll.values = true := by
  decide +kernel
theorem c20trlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trlr.values = true := by
  decide +kernel
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831959780942) c20trll c20trlr (by decide +kernel) c20trll_closed c20trlr_closed
theorem c20trrl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trrl.values = true := by
  decide +kernel
theorem c20trrr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trrr.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831922330091) c20trrl c20trrr (by decide +kernel) c20trrl_closed c20trrr_closed
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805358787) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661247067950) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 730373217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00f10fc4cf000c0c303cc03f0
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333338fce00cc30e000800e3038f0e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 730381217
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cf000c0c303cc0ff0
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfce00ccf0e0038c0e0c38cce
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 3290389217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30080c2c3f4002c00b0f100f403100c0c3003c40fd
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033c0cc00f003b00e0f0b3c23f08c0e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 4570389217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e303803303f400200c0c3003c43c2
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 5850389217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e303803303f400200c0c3003c43c2
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8410389217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc00f103f4f3000c0c300cc0cf0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033cf0e0f0800e3038033
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 9690389217
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b00203f40f1c3c70fd3cc4331ccc4c3100c0c30f0c7f31
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0ccc0e00cf00f0038fc2ff083c2330bcc2cf0b00e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 17370389217
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e303803303f400200c0c3003c43c2
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 18650389217
noncomputable def c29tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x26956b21a0be55ac868269434e1a0be50d38681a956b21a019900054a2f9434e1580000000c00d240003007c90000c01a9434e1a0
noncomputable def c29tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x693871950264e1c655d3400d325adf0034c940180563659a58718682f961c61a09a5a2c8682f968b21a06a5871868000000c501
noncomputable def c29tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114194850208) c29tlll c29tllr
noncomputable def c29tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x158d01abdd0d358d8000a386020050002838000028e1601ac61c65409b18719501ab21c65409ac87195aefb21c656bbf187195
noncomputable def c29tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xaef4e8b2b80021c669a0104e8b2b80993a2cae9ab0d3a1fafac34e87e00087199aabbd35ac7642b0d3a1f80028b269a
noncomputable def c29tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 42670658) c29tlrl c29tlrr
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187858186645) c29tll c29tlr
noncomputable def c29trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x26ae8b28bebeba2ca2fa6ad6b28bebeb5aca2f90ae8b28be026c68b2babbf1a2cae026b28b2babbeca2cae010c68b2b90ad6b28be
noncomputable def c29trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbeb0d3be1ebbc00dd4f42b0007d5e6ac34ef87adf000240ef74000d0f9ab871a2fafae1c68be74d000240c01802993b
noncomputable def c29trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 71640574142) c29trll c29trlr
noncomputable def c29trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2bbd3a25b301ab2896cebbd35a5b301a4e896cc0993a25b39ab871be1efae1c6f87beb5acbe1e6ae8b2f87beba2cbe1c040056b8f
noncomputable def c29trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xaefc61af1c09ac86bc7aefb21af1c09b186bc7aefc6896cc099386bc7aefb2896cc06b1a25b3026c6896cebbd386bc7
noncomputable def c29trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2596939187) c29trrl c29trrr
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 166118240135) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1120545966) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x871a2c5acc68b284e8c61b214e14d60150d300a003000), (unpackWindows 12 2 6 0xaefbeb9ab42b026adfbdd01a01074d006000), c29t⟩
theorem c29tlll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlll.values = true := by
  decide +kernel
theorem c29tllr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tllr.values = true := by
  decide +kernel
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114194850208) c29tlll c29tllr (by decide +kernel) c29tlll_closed c29tllr_closed
theorem c29tlrl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlrl.values = true := by
  decide +kernel
theorem c29tlrr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlrr.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 42670658) c29tlrl c29tlrr (by decide +kernel) c29tlrl_closed c29tlrr_closed
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187858186645) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trll.values = true := by
  decide +kernel
theorem c29trlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trlr.values = true := by
  decide +kernel
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 71640574142) c29trll c29trlr (by decide +kernel) c29trll_closed c29trlr_closed
theorem c29trrl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trrl.values = true := by
  decide +kernel
theorem c29trrr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trrr.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2596939187) c29trrl c29trrr (by decide +kernel) c29trrl_closed c29trrr_closed
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 166118240135) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1120545966) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21210389217
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00080f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3c38cce0038c0e0c38fce
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 22490389217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x83f103f43fd33c0ff000c0c303cc00f1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330ccc0ff3c38cce0038c0e0c38fce
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 730397237
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0f103f70fd3333ccc00c0c30c0300f1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33038033f00800ec03b033
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 730397257
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0080fdc3c703dc3f7cccc0c7c0c00c0c3033300f1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc033c0cf00ef00800e3038cf3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 730397277
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002f3300f100c0c3033330f1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33038033f00800ec03b033
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 730397477
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc00e303bc0e03c40fd00c0c3033f0002
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 15258293217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3fc00f10334f3000c0c300cc0cf0
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fcf0e030800e3038033
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 15258301217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c3c40cdc334f31fcc433100c0c30ccc40f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3038033c0cfcc2003b0c2f0080c2330b00e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 15258317217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f10334cf000c0c303cc0ff0
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fcf0e030800e3038033
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 15258373217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00080f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f3c38cce0038c0e0c38fce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15258381217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x83f103f43fd33c0ff000c0c303cc00f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f3c38cce0038c0e0c38fce
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 21210757217
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3400200340f10fc40cd3fc0cf00fc0f3000c0c3003c0031
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03f00cc3330cfcf0e3338c0e3c0800e0c38fce
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 8474797217
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e300bc02303800d3034c3100c003103c4002
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 21274797217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00083f10034c0d30c4f3100c00f000c40f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc30e3c38ccef30800ef008f02fc08c0e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1178813497
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230080f100f40fd30f0f3c00c0c303cc0031
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce0038c0e0c38fce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 23770837217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x8c0200f4cfd3ff7ff000c7f3000c3c30f3c00f1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ccfc3ffcfccce3f3830e0038c0e3c38c33
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 90877497
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c33038c02003bc0e00f40f133c403c00c303000c4002
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 730877237
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e03cc00e0008c0230380f133c4c0c00c303000c403d
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 730877257
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f7c031003c4003dfc0300031000c0300c3c030c031
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3cc000e000083002cc008300e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2202877217
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc0e300800ef038cf100f403100c303003c4002
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 731133237
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038033000800e30380f133c4c3000c303030300fd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 731197477
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc00e303bc0e03c40fd00c0c3033f0002
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8475045237
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 8475045257
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e00cc0f1000803100c000c30c4c02
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 8475045277
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 8475045297
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 8475045337
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 8475045357
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e00cc0f1000803100c000c30c4c02
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 8475045377
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 8475045397
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 8475045457
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c003c30c7c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 8475045477
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0038c0e00cc0023008c3100c003c03c7c02
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 8475045497
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c0330038c0e30cc002f0c40f1f0f003000f0c3c30c7c02
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 8475045537
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c43f10008c3100c00f000f0f31
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3338033303c30ef30800e3038f0e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 8475045557
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c003c30c7c02
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 8475045577
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccc0ff03800e3038033f008cf10008c3100c003c03c40c2
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 9755093217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e3038033003400200c0c3103c7c02
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 9755173217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020fc403d0008f3100c00f030c40f1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3338033303c30ef30800e3038f0e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21275045237
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330ffc020038c0e30c40f100c000c0330002
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 21275045277
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303803303c400200c00cc30c7c02
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 21275045297
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc083f1000bc0230c4f3100c00f003300f1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f3c38cce0038c0e0c38033
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 21275045337
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03330fcc0ef30800e3c3bc0203c400230c40300cc00cc3cc7f02
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 21275045357
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc080f10fc400230c433100c00f00330f31
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03330fc33f0c38f0ef30800e3038cce
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 21275045377
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03330fcc0ef30800e3c38302000bc023cc40300330c3103c7f02
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 21275045397
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33330ffc0e0038c0e00cccf10008c3100c00cc03c7c02
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 21275045477
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303803303c400200c00fc30c7c02
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 21275045497
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e303803303c400200c00fc30c7c02
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 21275045537
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc083f1000bc0230c4f3100c03f003f00f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfce00ccc3f0c38f0eff0800e3038cce
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 21275045557
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f020fc4002f008f3100c00fc30c40f1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03330fcf0e0038c0e0c38cce
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 21275045577
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c2000bc02fc080f133c4c3100c00fc3cc4ff1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfffce00cc3333c3bf0e0038c0ef03bcce
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 22555093217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03330fcc0ef30800e3c3bc0203340023cc40300cc0c3103c7f02
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 22555173217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc080fd000bc023cc40f100c03f030c43f1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfce00ccc3f0c38f0eff0800e3038cce
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1051373297
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430c03c43f103c03f000c0c303cc000c
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f33c38cce0038c0e0c38fce
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 91421297
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16aacda76005ada739d8016b9b4e760b56800acc000000000602a8d0000180000e002b30005ace739d8
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x566c740005a7671500019b59c540002b362810000000ca040004ece28100016b38a040004e76715
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293450852) c83tll c83tlr
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d5000034ac0028159ada2d50002a1d8002da76aba016a0541a88002ce76aba000b9b5aaeaa8e800050e00000540e08002800050e000aacdad54002ce73b55000b69ced54002e6d3b552d50000fba4000000a816
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294824757) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xacab36cdad69da73b66d3b4e739cc0050000), (unpackWindows 4 3 5 0x16a5aa00028000), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293450852) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294824757) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 155421297
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5aba739d8ab6ae9ce76005a8e739d8016b674e762adad9d39d8ab6a39ce76005acece9d8016a01ce760003800acc0000000006034538000180476a000e762ada80739d8
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11a28003b1d00000566c740003a76715aa3401d9c5400059d6715000139d9c540003ace28100013b38a06a8d0000281ab6b39ce76005a800a4640000000ca040002b36281
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb540e76775468a0000e08b56ce73b552d5ae9ced54002ce73b552d503b3bba40028e73b552d5a39ced56a8e8073b55016b39d9cd4002ceceb55000b674ed54002ba73b55
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0566b68b540000d2b2d5ae9daae8002ce76aba2d5b39daae80028e76aba2d5a39daaeaa8e8076aba000a0001438000000a816000b675aae8002ba76aba
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1377154) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24376043169) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x56673b3a761ced675803b4e7374e639cece980739d9c00280018000), (unpackWindows 8 3 5 0xaa3b546805a96ad2d508d140028000), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1377154) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24376043169) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 219421297
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f0cc4f331fccc7f00c00cc73030000c030303c0330331
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03bc003fc3c8000ec003bc0320c3c80032c0337c0cdc00cb30f2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 283421297
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100337f331f0cc4f331003c7f00c00cc73030000c030303c0330331
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30003f000c300e0003b000e0000c30f2cc3cb0032f03340032f00cbf0f2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 411421297
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100c34f00c030c403313c3c0f3f0000c030303c0c0fff0
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ef000c3f320c3c8000e0ff3400320033430cd0cf343332
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 475421297
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x566c740003a76715000139d9c540002b362810000eb38a040004ece28100016759c5405a800a464016ae9ce76005ace739d8016a3b3a7600000000180ab7a0000600003800acc0016b674e7600000003281
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb540000d2b000a0566b68b568000eea000ae9daae8000000a816000b675aae8002ce76aba00000540e08002ce73b552d5a000edd4002d9d3b55016a01d9cd40028eceb55000ae9ced54002800050e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293516961) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2b339d9d3b59d600ed39cdd39d9d31d9c00280018000), (unpackWindows 4 3 5 0x16a5ab40028000), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293516961) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 539421297
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0fc3c0fcf0ffcc3f3303fcc0f0f0ff0c03c303f0c0f030000c03030fc0c0f330
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d00c34330d003c40c3100cc40c0d3fc30fc0c3cc33fff0fcfc0fff03c0300031
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33320f0c8fc320c0c8ffcd000c8f0323cf34fccd0cf34f0cd0033430cd0f3343fcd
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfc3f330fc3c3f3c0fcc03f0c0fc0c30f038000e0c03830f20fcc8ff320f3cbc003
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 731421297
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc4f00c000c03030cc0c3f00c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc000e0c03830f200337c0cd000cbf0f2
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 795421297
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16ae9ce76005ace739d8016a3b3a76005acece9d8016b674e762adace769b8ab6b69da6e2ada80769b8000000006036538000180ab6ae9da6e0003800acc0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d67150000e9d9c540004ece2810000acd8a06a8d8076715aa360000a040000003281016a3b4e76005aced39d8016a00291900003ace281
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d5b3b4ed54b540ecee6d000b39ced54002da73b552d5a3b4ed54002ceceb55000b674ed5405ad9dc6a146ca000ec740000159b1d016b69d9cd4002ba73b55
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb56ceceaf22d5000036ac002da76aba000a0566b68b568eceaf2000b675aae8002ba76aba00000540e08002800050e0000002a058002ce76aba
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1216146834306) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274069) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x159b4ed39d9d3b59d600ed3b4c769da739ce6e9cece9cece1d9c00280018000), (unpackWindows 7 3 5 0x1546c05a96ad2d508d940028000), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1216146834306) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274069) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 859421297
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16b39ce76005ad9d39d8016a39ce76005aba739d8ab6a000e76005acece9d8000000006011b38000180000e002b30005a80739d8
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159b1d0000e9d9c540004e76715aa36000ec740002b362810000000ca040003ace28100013b38a0400059d6715
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293450852) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a8d8000382000ae9ced54002ce73b552d5001db9b4002d9d3b55016a39d9cd4002ceceb552d5a01ced540028e73b55
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb540000dab000b39daae80028159ada2d5a01dabc80028e76aba000a0001438000000a816000b675aae8002ba76aba
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1377154) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24308991649) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x56673b3a761ced675803b4e7374e639cece980739d9c00280018000), (unpackWindows 6 3 5 0x2a8d80b52d5a5aa00028000), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293450852) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1377154) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24308991649) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 923421297
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033f00cc000e0c03b3033000c800f100334f00c000c0303000cc430f2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1051421297
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0300c3100cc4f3f0000c030303c3c0fff0
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0330c3c8000e0c03800320033433cd0ff343f32
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1115421297
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033003803233c8c0ef3c40f133c7c0c00c0c300cc40cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1179421297
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03333cbcf200380f10337c0c00c0c300cc4032
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 91421497
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303bc0e33c80cd00c800e33c433103c4c3000c3030f0f3cf1
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 155421497
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16b39ce76005ab9939d8016a39ce76005ab2739d84f6a000e76005ad9cc9d8000000006034538000180000e002b30005a80739d8
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e8a000ec7400039967150000c9d9c540004e7671500013b38a040002b36281aa740000a0400000032810000cb38a06a9d0076715
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293450980) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4e8a0000e08002ce73b552d523b3bba4b548e76775000ae64ed540028e73b55016b3b39894002d9ccb55aa7a01ced54002b273b55
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb548000d2b000ac9daae8002ce76aba000a0566b68002b996aba000a0001438000000a816aa7a01daae80028e76aba
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1377154) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415965) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x2b339d993b0e76732c01da739b2731ce6e64c039ceceb39800280018000), (unpackWindows 7 3 5 0x154f6a9d00b52d529d140028000), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293450980) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1377154) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415965) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 219421497
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf100cc4f331fccc4f03c000c03030cc0c3f03c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c000e0c03830f2f03340032f00cbf0f2
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 283421497
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33700cd003c4f331fccc700f1c0cc7f03c00cc73030000c030303c0f3c331
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c003fc00c0003c0038300ec000f30f2fc3cbc032000cb00320c3c8000e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 411421497
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0300c8cf2003833103c4c3c00c0c30f0f00cd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 475421497
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc034f00d003c40c3100cc4000d3c0f0f3f03ffc0f030000c030303c3c00031
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300efc00c30f20ccc83f32000383fcd000c830cd03c3400cd0cf343032
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 539421497
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc0333c800e30380f10337c3c00c0c300cc4032
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 731421497
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e767150001c659c54000327671500013b38a0400000032810000cb38a040002b36281016b39ce76005af1939d8016ac9ce760003800acc000000000602a9d8000180016a3e3276005a800a4e4
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0566b68b548000dab000ac9daae8000000a816000bc65aae8002ce76aba00000540e08002ce73b552d52000f9b4002f193b55016a01f18940028f8cb55000ac9ced54002800050e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415965) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf8056673b3276e32d39cd939f1931f1800280018000), (unpackWindows 4 3 5 0x16a5aa40028000), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415965) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173
