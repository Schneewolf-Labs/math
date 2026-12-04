import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c105M : Machine 4 := unpackMachine4 795421497
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a002939005ab2739d8016b39ce76005abb8c9d8000000006036538000180000e002b30005af1939d8
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x139d9c5400071967150000c9d9c540002b362810000000ca0400032ce28100013b38a06a9d8076715
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928496607873) c105tll c105tlr
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d5200036ac002ce76aba000a0566b68002f196aba000a0001438000000a816000ac9daae93b28000382000b39ced54b548ecee6d000bc64ed540000159b1d016b6771894002bb8cb55000ac9ced540000150382
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1353585802013) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2cee01599cecc9db8cb00769ce6c9cf8c98ece771800280018000), (unpackWindows 6 3 5 0x2a9d80b52d529d940028000), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928496607873) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1353585802013) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 859421497
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaa76000ec740003276715000139d9c540002b362810000cb38a040004ece2810001c659c5405a800a4e4016ac9ce76005ace739d8016b6e3276000000001804ece0000600003800acc0016bc64e7600000003281
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb548000dab000b39daae80028159ada000bc65aae8002800050e0000002a058002b276abaaa760000e08002ce73b552d5201db9b4002f193b55016a3b71894002db8cb55000ac9ced540000150382
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415965) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0xedc02b339d993b719600ed39cd939f193b71800280018000), (unpackWindows 5 3 5 0x553b016a5aa40028000), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415965) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 923421497
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef0cc03233c800e0cc40f100c0c30f0f00cd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1115421497
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0f03c3c3c0fcf03cfc0fc303ccc0f030000c030300f0c0ff30
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3400cd00c34330d03c340331003c400313ccf0ff3c030c40c0d
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc83f32000c830320f0c8f3cd0ff34fccd3c3343ccd0cf34ffcd
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0cc300e0f3c8000e0f03bf333
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1179421497
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300e0f3c8000e000c800f10033430f23fcf0fc3c3ccf03c30000c030303c0f00331
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3ff3cff3f3ffccffc33fcccff0f33ff38fcce3cf383f0e0f038330e3c33bf033
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 155437217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c00e30380cd00c0c3003c4032
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 219437237
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e0c0c00e00c80f230380f133c4c3000c303030300cd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 219437277
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f100334300c000c03030cc0c3300c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c03030cc0c000e300c800f2303c8300e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 219437297
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb00320033700cd30337300c003c73030000c030300c03300f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f330300c0f030330c0f000e0c038c0f2003cb00f200038c003
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 219437497
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033400f100334303c000c03030cc0c3303c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0cf00300c0c000ef00c800f2f03c8300e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1563437217
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e0c0c0c3033403200c0c3003c400e
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 2843437217
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f030c00f3038c32003830333340f10337c3000c0c3000c4032
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 4123437217
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e0c0c0c3033403200c0c3003c400e
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 9243437217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33433cd030c400f100334f3f03ffc0f030000c030303c3c00031
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c03030030c000f0fcc8000e000c830320ccc8300e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 14363437217
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0c0c0c3033403200c0c3003c400e
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 15643437217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf10334ccd30c40f100c0c30f0c0cf1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3ff038303f0c800e30380c3
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1755437217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f103340310fc3ff003c7f3003c3c3000c0c303cc3cf0
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30f3c38cce3f3800e3038c323f340323cc830e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 3035437217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd00c40f10fc7f30f3c3c3000c0c303cc3ff0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3cf0e3338fce0038c0e00c8c323cc830e
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 8155437217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3038f0e0c0cf323f3403230c800e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 9435437217
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3038f0e0c0cf323f3403230c800e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 10715437217
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3038f0e0c0cf323f3403230c800e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 11995437217
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0e000c3033cc800e3f3403230c8c0e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14555437217
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030cfc00e3038f0e00c8c3233343cd3f34f32
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15835437217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3334cf100c40f13fc7f30f3c3c3000c0c303cc3ff0
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33ffc3bcceff38c0ef038f3200c8c320038f0e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 18395437217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd00c40f10c37f30f3c3c3000c0c303cc3ff0
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cfc0030c0ccc30038c0e00c8c323cc8f0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 20955437217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40cdffc003103c7f3003c3c3000c0c303cc3cf0
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33f3c38cce3f3800e3038c323f340323cc830e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 22235437217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ff000c40f13cc3f3000c0c30f0c3cf0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3038f0e0c0cf323f3403230c800e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 795437217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc00e303bc0e33c40cd00c0c3003c4032
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 859437237
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038333003803233c8c0ef3c40f133c4c3000c3030f0300cd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 859437277
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033400f100334f00c000c03030cc0c3f00c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc03333cccc000ef00c830f2fc3c8300e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 859437337
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303833300c8cf2003bc0c03c400c00c0c3030300cd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 859437377
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf20038c0e03c40cd00c0c30f030032
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 859437537
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3cfcf0f3000c0c300fc0cfc
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0ccc30e3c38cce3fc800e033403233c8c0e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 859437577
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c38cce3038cf2003830e0337f3c03c4f3000c0c30f0f0032
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2203437217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0ff03800e30383330334cf1f3c4c3000c303003c4032
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3483437217
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c8ccdf33703203340f1c3c7c3000c0c30c0c70cd
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff3cfc0fcc3cf33fccc333c038c0ecccccf3
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 4763437217
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbc0cd000c800f1000c03030cc0c000cd
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0f33c03ff3330c03803333cccc30f3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 9883437217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3c340f130340cdffc3f30f3c3c3000c0c303cc0031
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0c3c00ff03ff0f33ccf0e0ccc00e30c8f323038ff3
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 16283437217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf10334ccdf0c40f100c0c30f0c0cf1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff038333f0c800e3038cf3
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 23963437217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33cfc3f333830e3c3833300380cd00c8f3000c0c3003c4c0e
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1179437237
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c0c3c300f1ccc0f3000c303030c30f0
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf0efc3bcce0038c0e033403203cbc0e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1179437457
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e00ccc300e033c8000e3c038f0f100334333c000c03030003c40032
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1179437497
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380cd00c80f230f0f3c00c0c303cc00f1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30ccff33f3ccfce0c38f0e333bc33
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1179453497
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c40fd00c8c3c00c0c303cc0f3c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccfce0c38f0e333bc33
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 24475477217
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e0f0cc3f03f403200c0c3003c400e
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 25115477217
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3ff403200380fd00c0c3003c4cfd
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1307509297
noncomputable def c151tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5414045e133705011784c86da0022ee0003811784c3c14045e1300038008bb801da0022ee15050000ba000000000600f050000ba0dc140002e820a68008bb8
noncomputable def c151tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a2f3bd001da8bcef40f0dde7784c543779de13370dde7784c3c1579de1315055e7784c5436045e13370d811784c000f79de1337055e7784c
noncomputable def c151tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034417174604) c151tlll c151tllr
noncomputable def c151tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x86e0005f2a400381179b5000179de6740780017ca982a0005f2a61b6cef3bd00000000ca04076cef3bd086da8bcef40003cef3bd0829b3bcef40000011799d
noncomputable def c151tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf0dde779b5543779de6d4f055e779b5541579de6d77055e779b55436045e6d770d81179b55414045e6d770501179b53c36045e6d4003de779b5
noncomputable def c151tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032135473589) c151tlrl c151tlrr
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243754408912) c151tll c151tlr
noncomputable def c151trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x86e08bcf6a80784ef3daa00013bce87807822f3daa82a08bcf6a8002800040e00000021c580004ef338200000438e0800022f3382000179d0e0800022f3a1e
noncomputable def c151trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf055e746c2541579d1b0950d810e6c2dc360439b08003de746c254140439b0b705010e6c286e13bcf6a8003810e6c23c140439b08f0d810e6c2
noncomputable def c151trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244203199914) c151trll c151trlr
noncomputable def c151trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a08bce9ba1b822f3a6e82a00021d9a1b8000876601e08bce9b950c800045edc32000117b70dde746c23c3779d1b0950dde746c23c3200011780780008766
noncomputable def c151trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a84ef355f86e13bcd57e0a822f355f86e08bcd57c0784ef355f82a0002157e1b8000855f82a13bce9ba1b84ef3a6e01e0002157c07822f355f
noncomputable def c151trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32295041646) c151trrl c151trrr
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3781012440770) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3783294155189) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b81179de68bcc0040000), (unpackWindows 11 3 5 0x1b86d50d9e1b86e105400786e0a541478280038000), c151t⟩
theorem c151tlll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlll.values = true := by
  decide +kernel
theorem c151tllr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tllr.values = true := by
  decide +kernel
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034417174604) c151tlll c151tllr (by decide +kernel) c151tlll_closed c151tllr_closed
theorem c151tlrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrl.values = true := by
  decide +kernel
theorem c151tlrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrr.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032135473589) c151tlrl c151tlrr (by decide +kernel) c151tlrl_closed c151tlrr_closed
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243754408912) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trll.values = true := by
  decide +kernel
theorem c151trlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trlr.values = true := by
  decide +kernel
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244203199914) c151trll c151trlr (by decide +kernel) c151trll_closed c151trlr_closed
theorem c151trrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrl.values = true := by
  decide +kernel
theorem c151trrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrr.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32295041646) c151trrl c151trrr (by decide +kernel) c151trrl_closed c151trrr_closed
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3781012440770) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3783294155189) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 2587509297
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x768eb7854dc3601d6ee1b0d800384c000e045e1500038008bb8000000006014538000180564e0000600f0d8075bb8
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21b80eb7aed3c140003285b0500039d501e03adebb60ac8003a9ddc140000a040000003281828a000ea740000117a9d
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2316747634772) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21b80eaedaa3c1401d5c5b705007571601e03abb6a8002800040e82b20000e08000010e38200008bd4e080000008716
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36d8007555f86e0000143c078000855f3b6001d557cf050075766db6001cf6a8003d6f56c26c375bd5b0b7050075766
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020055207338) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2242644018050) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75b811700ea00200018000), (unpackWindows 13 3 5 0x361b82b30dc36d81db001e10db4076ee0a3c14001e0a28000), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2316747634772) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020055207338) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2242644018050) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 3867509297
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30032f03f40032c03f700f1003f4c0fdfc33330cc3c3333030000c030300c33000f1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00fc003bf3f200038300eccfcbc3f20cfcb03f2f00c803f230fc8f3f2
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 7707509297
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f20038c0e03c40fd00c0c303330032
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 8987509297
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd3c3f43c310f3303031003c7f3f0fffc3f030000c030300fcc030cc
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f33c3c33ce0c0380f0e0ff38ff3200fc8f0323fff40032030c8000e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10267509297
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc03c7cf03fc3c3000c0c3033c3ff0
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf30383cec03cf320fc8c323ff40320cc800e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14107509297
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdfc33000f1003f430cc000c03030cc0c0f0cc
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f00038300e300fcf3f2000c803f20cfcbf3f2
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 15387509297
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76bb33cf0000eecd7360003cf35cd801da3abb3c00038119854000000006017b38000180000e00232e0003e6b9854
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c175766754003d5d9ab5000f99e6ad400066b9a9d0000000ca060bd8003a9d00000466a74f058000da1
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31892651248) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f35b1e000a000103800000087160000ecd6c78000573538282f60000e08000010e38200008cd4e0800066b6382
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e13cd579c07800085e701e0ecd579c003e67c6c201e0eccf8b80784f33e2e000f5771b08f05807576e
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32227651118) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032375998933) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66b9ccf3576408ccf35766a01d6799bb331d5c00200018000), (unpackWindows 5 3 5 0x417b01e0782c0038000), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31892651248) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32227651118) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032375998933) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 16667509297
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76cb32cf001db5ccb3c0003cb35cd8000f5cd73600768072cf0000e04661500038eb9854000000006020bd8000180000e00232e0003e6b9854
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15cd4e08f058003aed00000438e080002335382000e3966ad4003e659ab50000000ca040000119a9d00019ae6a740038eb9ab5
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810084080) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3971b080784b32e2e01e15ccb8b80780075e2e00015cd6c78f058000da2000a0001038000000871600012cd6c780780072e2e
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e15cd579c07800085e701e001d579c0784b355e73c179966558f058eb9956000e3af1b08f0580039563c163966558f05e6b9956
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046857410) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107701122) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x335c8eb9ccb2396408cd735966a01d6b994b3200e400200018000), (unpackWindows 4 3 5 0x1e0782c0038000), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810084080) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046857410) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107701122) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 20507509297
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc00e00c83f230380fd3f300f13fc003030c0cf033303fd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 21787509297
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b03f0fc800e3038cf103f4ccc00c0c3003c4032
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 1307509497
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc0f00380320fc8c0ef3c40f133c4c3000c303033f00fd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 2587509497
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e6accd83c7a01d72e000381198d4000f5666350f1ecb32cb8000000006015b38000180000e00232e0f1ed732cb8
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e23ae6bd4f155735db101e39966bd4f150000da18ab6000ea740000119a9d00015666a74f154b35db1
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x788eaeeaa00000021c5800066acb1e01e3993baa8000559638200000438e0800023353820000ccd4e08002800040e
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e39ab159cf15007576e01e2002159cf154b3276e000f5cd591a2ade6599568ab63ae6558f15573276e
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018385990) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2383035761538) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0xeb9ccb3566408cd735966a01d6b994b32cd5800200018000), (unpackWindows 5 3 5 0x455b01e278a80038000), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018385990) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2383035761538) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 3867509497
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f400f1003f430fc000c03030cc0c3f0fc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c300e3c03ff3f2f00c803f23cfc8000e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8987509497
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f4ffc03c4c3d33c0ff000c0c303cc0cfc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c0cef03ff0f0038c0e00c83320fc8f0e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 10267509497
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f20038c0e03c40fd00c0c3033f0032
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14107509497
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f430fc0f3f000f10fcc3f3f0000c03030fc0c3fff0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f3fcfc0f0e0cf383fce00fc8000e3fff40032030c8300e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15387509497
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8af379de7b4f15cddccb18af239de7b4000719799d8af2000e674000011799d3c560003284003bb8cbd0000e045e330003f1978cc5e7601ceee000000001805e4e00006000038008bb85e773bceee00000003281
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e2ee3177e2bcde6edf201e2002177cf15cef3766000f3771918f1580737668af239bb7c80788e6ee2e00000021c580003b8ca1e0001c650e08000010e38200008bcce0800032f3382000a0001038078de6ee2e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2387062293378) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4ddcbcee39df8cb81179de601cef370e6e771800200018000), (unpackWindows 5 3 5 0x457901e278ac0038000), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2387062293378) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 16667509497
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10e3823c5639de794f15de779e50001a65e67400000032810000045e674f1580039e58af201cefa0003e9978cc000f3d32f400038008bb8000000006022bc8000180000e045e3322bccef3be8
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e2002177c078cf4c5df000e39e9918f158e7acb23c5779eb2c8003de7a64601e201cf4b80004f4ca1e3c560003288002800040e0000cbcce08000699438200000021c58078cef3d2e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36647810) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbcf439eaf3b8e77d32e045e77980739e9800200018000), (unpackWindows 4 3 5 0x1e278ac0038000), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36647810) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 20507509497
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f20038c0e03c40fd00c0c3033f0032
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 21787509497
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f103f4cfd3fc0cfc00c0c3033c0ffc
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f3bc3ff3fc00e00c83320fc8c0e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 23067509497
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f333bc3f0c3800e3038f0e00c80f103f4f3000c0c3033f03f2
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 91517277
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c800e30380f100c0c3003300fd
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 91517477
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c800e30380f100c0c3003f00fd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2843517217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d03f403100c0c30f0c00f1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c330c800e30383c3
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 4123517217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038c0e0f0c0fd00c0c3003c4032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 15643517217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e30383c330f40fd00c0c3003c4032
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16923517217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0038c0e0f0c0fd00c0c3003c4032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 475517337
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30f0cfc33ccc0030c0c00c0c303cc3c0c
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30038c0e3c38cf203c40fd00c8ff2
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 475517377
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7cccff33c0c00c0c303cc3f0c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c38ff203f403233c800e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 475517477
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e00f0c300e0cfc8000e3c03800f1003f4f0fc000c0303003cc40032
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 475517537
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0331f3f03fc3ff3c3cfcf0f3000c0c300fc0cfc
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383c30c38f0e3338ff200380320fc40fd33c8c0e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 475517577
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc0cc40f1f0f3f3c00c0c303cc3cfc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c38cce3f38c0e33c8ff2003830e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 731517477
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e303bc0e03c40fd00c0c3033f0032
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 5915517217
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c8cfdf3f703203f40f1c3c7c3000c0c3030c70fd
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cfffcf3f33fcc033c038c0e0fcc00f
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 12315517217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80fd33f4ffd03c4cf100c0c303cc0ff1
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff383330fcff0e303bc0e3c3bcce
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 18715517217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4032f0c40f100c0c30f0c00fd
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f303bc330fcccff
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 3483517217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c32f3f70fd33f4032c0f40f1c3c7c3000c0c30c0c40fd
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf3c038c0ef3cfff3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 4763517217
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd00c8cfd03c40fd0ff7cf03fc3c3000c0c3033c3ff0
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f30f3b3ce333cc0e033800e0cc8f32c03b0ce
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 16283517217
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00e30383f3f0f40fd00c0c3003c4032
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 17563517217
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef0383f303f403200c0c3003c400e
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1179517237
noncomputable def c192tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf5a33ee7d33d68b3b9f4cf5953ee7d33d650000eb000000000600003b3b9f24000f3ee7c93d6533b9f4c
noncomputable def c192tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb2bd99f6d92d1f019db6401fd99f6d9007f019db643fa20033b415e8800ced08fa20033b42caf019db64
noncomputable def c192tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939577040) c192tlll c192tllr
noncomputable def c192tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3faddccd5d15eb000c5748fac00315d23e8f733ee8000fdccfba0fe8f733ee857a3dccfba0feb000c574
noncomputable def c192tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fc06773155eb001d7a98fac0075ea4000667dc9d8faddccd5d0000000328100000677274feb001d7a9
noncomputable def c192tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1506316334452) c192tlrl c192tlrr
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3100805421924) c192tll c192tlr
noncomputable def c192trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00018380000194382000199e8e0ad1f667dcc5b47c067731407f667dcc5b2bd99f73140007729382
noncomputable def c192trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3faddccf5195eb000ca3e8fac00328fa3eb77338aa0001dccf478feb77338aa57addcce2a8feb000ca3e
noncomputable def c192trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51734) c192trll c192trlr
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf5a33ee67ec003cfb99fbf5953ee67efd6533b99fb00013ee520c003b3b99fbf5a2cee67efd678000676b2bd99ea36ad1f667a8dab47c065236a3eb7733d4601fc065236acaf01948da01fd99ea36800033b9483
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1506316336454) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3070634876101) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199f40cecfb96773dccc0060000), (unpackWindows 10 3 5 0x2d1f595e01fd1f595eb1fd6f5a3eb280038000), c192t⟩
theorem c192tlll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlll.values = true := by
  decide +kernel
theorem c192tllr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tllr.values = true := by
  decide +kernel
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939577040) c192tlll c192tllr (by decide +kernel) c192tlll_closed c192tllr_closed
theorem c192tlrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrl.values = true := by
  decide +kernel
theorem c192tlrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrr.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1506316334452) c192tlrl c192tlrr (by decide +kernel) c192tlrl_closed c192tlrr_closed
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3100805421924) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trll.values = true := by
  decide +kernel
theorem c192trlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trlr.values = true := by
  decide +kernel
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51734) c192trll c192trlr (by decide +kernel) c192trll_closed c192trlr_closed
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1506316336454) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3070634876101) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1179517257
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c0f40fd3fc0ccc00c0c3033c0fcc
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce33cc3f30fc800ecff40320cc8c0e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1179517477
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f103f4cfc00c0c303cc0ffc
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0038c0ef03bf0e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 411877357
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc0e30c800e000c0f10034c0c00c000c00c4032
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 411893357
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330c800e30380f10034c0c00c000c00c4032
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 411917357
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc0e30c800e000c0f10034c0c00c000c00c4032
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 411973357
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80f10fc403d3030f0c00c00f00030031
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc033c0ff033c38cce0038c0e0c38c03
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 411981357
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330c800e30380f100f4c0c00c000c00c4032
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 411997357
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f100f40323030f0c00c03300030031
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03030cc030038c0e3c3bc03
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 2971845577
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc733c3cf3f3c30f3c3c00c003cc0f033c
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3323ccbf3230cbc32c3c4032c0c8332
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b30e3c3bf0e303bc0ef3c800ec03830e
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcc3303fc0f3c0ff03f338c03f00ccc3
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 15771845577
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313cf3f3cf0c7c3c00c003c30f033c
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380f2f3c8332f3c4032f0cbf32
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cccef33bf0ef03830e3c380ce
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc33c0ff03330cc3f
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8155917217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03003c0030038c0e300cc0d00c80f100c00310034c32
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 14555917217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c8c0d3c340cd00c40f100c0c303cc000d
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc300fc3033c0ff03000cc030038c0e3c3bc03
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 20955917217
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8c0d3c3403203c43f100c00f000c400d
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc300ffc033c0ff033338003303830e3c38c03
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1755989217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f0038c0ef03803d00c80f100c303033c40f2
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14555989217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c803d0cf4cfdf3c3ff000c3c30fcc00f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf03330cfc33c383ce03c800e3038c03
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1755997217
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300c0c33038cf2003bc0e00f4cf1f3c433100c303003c4032
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 9563893217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f3038c03f00c03230c80f100c0031003400e
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 9563973217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe303803230c8f3203c43f100c00f000c403d
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fcc3003cc0ff00cf033c38cce300ff03
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c211M : Machine 4 := unpackMachine4 14683901217
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0fcf0ff3c0f0f03fcc3ff30fc3c0f3303f0c3fc30fc0c000300c0c0f0300f0c3f330
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f334f0cd0f33400cd03c343f0d0c334030d003c40c0d030c4fff0fffc0003100cc4330d
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c30033c00c300e0f3c8000e0f0383f320f0c83332000c8f3cd0ff34ffcd0c0c830f2
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3ccfc3f3f3f0fcf03f0f0fc333f000fcf3c33ff0cf0c33cc0cff033f30c303f
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 21211877217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3403233340f10fc43cd3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fcfce30ccf0e303830e3338f33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 23771877217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe3038cf23f340323fcbff003c7f3000c3c30f3c0ccd
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffff0ffccfff3ff3fcf33c0fcfce3c38cce30cfc3f
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 731893257
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380f100c3c300c30ccd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 731893297
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c8000bb001f3a7eaec0149807a7a89aa7a7e9ea0149e9fa7a800000bea8700006afaa1c000000006026a480001809aa600014326a9807a7a8
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4d43d3f5355350003d25a4d4000f4955350f4fd4d0527a7e957000000032819aa7a7e94f000069fa7d0052600015700003f4f281
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840426812) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3f4c816000ba7e98f80006990382000a0001838000000c816000e005f594003bf57d6554d4fd3f5369353f4fd4d0028fd3f5340000190382
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x28fd5e7ad5353f4f9eba4d4fd3e7ac00a00179eb54d4000e7ad5350f4f9eba4d4000120c003800ccc3000efd3330e9350f4f9eb
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336091779) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2700410189) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x34fd007a7eae005dfa78f4f7e9800300018000), (unpackWindows 7 3 5 0x50149cd53a4d4a9a80038000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840426812) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336091779) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2700410189) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 731893357
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031fc33cccff300f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c8fcdfc34ccdf337fcd
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 731893397
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c3803330cc00e3334fcd00c8c0e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 731893457
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e30cc0320038c0e03c4cf100c3c300cf0ccd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 731893497
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccc0e00c800e30ccccdfcf00f10cf0030f0c3c3c3cf3ccd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 731901237
noncomputable def c220tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c220tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c220tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c220tlll c220tllr
noncomputable def c220tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c73ccc333ccc0f33fcc
noncomputable def c220tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c220tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c220tlrl c220tlrr
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c220tll c220tlr
noncomputable def c220trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc034c0df03730d
noncomputable def c220trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323ccb0323f37fcd00c8c32
noncomputable def c220trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c220trll c220trlr
noncomputable def c220trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc3830ec038c0ef03b30e
noncomputable def c220trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333f3bfce30ccf33
noncomputable def c220trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c220trrl c220trrr
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tlll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlll.values = true := by
  decide +kernel
theorem c220tllr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tllr.values = true := by
  decide +kernel
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c220tlll c220tllr (by decide +kernel) c220tlll_closed c220tllr_closed
theorem c220tlrl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlrl.values = true := by
  decide +kernel
theorem c220tlrr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlrr.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c220tlrl c220tlrr (by decide +kernel) c220tlrl_closed c220tlrr_closed
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trll.values = true := by
  decide +kernel
theorem c220trlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trlr.values = true := by
  decide +kernel
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c220trll c220trlr (by decide +kernel) c220trll_closed c220trlr_closed
theorem c220trrl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trrl.values = true := by
  decide +kernel
theorem c220trrr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trrr.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c220trrl c220trrr (by decide +kernel) c220trrl_closed c220trrr_closed
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 731901257
noncomputable def c221tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55d9003555803d7640003560055d981a415803d7660690560055d900000a740000000000c0051c9000003000077c000074c055d90000d580
noncomputable def c221tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d76555555600f5d9415555801576555555600f5d90d55558015765a4155600f5d969055580157643555560055d941555580
noncomputable def c221tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270312360203648) c221tlll c221tllr
noncomputable def c221tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x760687400005606901564a1400e06875764a0e0690150000000031404000081a4050100001d81a1404000042069015
noncomputable def c221tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1555606974000541581a5d5d93d0560697400050d581a5d1576606903ca455d95606903d00015a4206975764f0d581a5d
noncomputable def c221tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 177326314807333) c221tlrl c221tlrr
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411535176369409) c221tll c221tlr
noncomputable def c221trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x193d7415560650055c3555819593d70d5560650055d055581940157690560650055e0690819401570035606564f5c00d5819593d769056065
noncomputable def c221trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5d93c381a5d0800000003121600014381a5d08000000c4870264f5d5555819400070007607d64a1400001c08000500000c0e
noncomputable def c221trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1474605441125) c221trll c221trlr
noncomputable def c221trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64f5c00e065ac000700031f4b0055c00e065ac000501d8176a5d93d081a5d080005560697425d93d581a5d08a14700000903
noncomputable def c221trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55c001d660c01575558196b64f5d556065ac01574158196b64f5da42065ac01570d58196b64f5c356065ad93d74158196b
noncomputable def c221trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1474935921003) c221trrl c221trrr
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22582564674) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411558083041885) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x7605558105600d581a42000380001d56069081a0e06955554155435556905400d581a40000c0000c0000), (unpackWindows 10 3 6 0x1576593d70055d764f5d928a1470001d9285000140000), c221t⟩
theorem c221tlll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlll.values = true := by
  decide +kernel
theorem c221tllr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tllr.values = true := by
  decide +kernel
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270312360203648) c221tlll c221tllr (by decide +kernel) c221tlll_closed c221tllr_closed
theorem c221tlrl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlrl.values = true := by
  decide +kernel
theorem c221tlrr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlrr.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 177326314807333) c221tlrl c221tlrr (by decide +kernel) c221tlrl_closed c221tlrr_closed
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411535176369409) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trll.values = true := by
  decide +kernel
theorem c221trlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trlr.values = true := by
  decide +kernel
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1474605441125) c221trll c221trlr (by decide +kernel) c221trll_closed c221trlr_closed
theorem c221trrl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trrl.values = true := by
  decide +kernel
theorem c221trrr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trrr.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1474935921003) c221trrl c221trrr (by decide +kernel) c221trrl_closed c221trrr_closed
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22582564674) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411558083041885) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 731901277
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f100c37c30d030c4fc31000c0f030fc033fc31
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3033cc0ccf0f3fccc8000e000cbc0320ccc8300e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 731901337
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f1f333fcc00c400d
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c8fcdfc34ccdf337fcd
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 731901357
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 731901377
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0cfc33cf000c3c30fcc3ff0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038f320038032f334fcdff34c32
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 731901437
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 731901457
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1576555555601764b00000501157650395560055d90d55558015764e555560055d90000d58015765a40e560001df00001d300000000000c0051c9000003001576400002dd055d900355580
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x540e81a5d0001435606974000001d81a1d2c51c0003809455d981a40e2d00000e81a405400005606901500002069014040000760685015d92c381a405592c500381a1d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14000030380000000312160001c001d81f592c5000007020000003121c0801570d5560650055ce5558194015700356065000155560697401576903a0650055d03958194015755556065
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1575558196b0055c001d660c015740e8196b0055c356065ac01573958196b2c51c0000240c000700031f4b00014e81a5d080005560697420001407605da801570038196b
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710149442) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22436911709) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x1d81556039580356040e8000e000075581a3a068381a55554e5550d555039500356069069038000c0000c0000), (unpackWindows 8 3 6 0x1576401575d92cb1470001d92c5000140000), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710149442) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22436911709) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 731901477
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x55d939555580157655555560055d90035558015765a395560055d90d5555801576400002dd055d90000d5800000000000c00b1c9000003000077c000074c055d981a39580
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x50d581a5d00014e560697592c70000e02515764381a38b4000568e81a5d00001581a4055764b00381a1d000020690140400007606850100000e81a4054000001d81a1d
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x500000c0e00000000c485800070007607d5d92c00001c08000000c487020055c355581940157395560650055e068e81940157003560650055da3958194015755556065
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1575558196b0055c001d660c015768e8196b0055c356065ac01573958196b64b1c0000240c000700031f4b00014e81a5d080005560697420001407605da801570038196b
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710149442) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22906673757) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x76055580e5600d581a3a000380001d56068e81a0e069555539554355568e5400d581a38000c0000c0000), (unpackWindows 7 3 6 0x55d90055d764b64b1c0007000140000), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710149442) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22906673757) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 731901497
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc501157660395560055d939555580157655555560055d900000b740000000000c0192c9000003000077c000074c055d90e039580
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14e560697455d900380e2d0001603a06974000001d81a1d00001d81a140400003a06901500001581a4055764b0000e025
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2175010049) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xc4858000000c4870200014000030380157555560650055c380e8194015780e560650055ce555819400070007607d
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55c001d660c01573958196b0055d556065ac000700031f4b00015581a5d08000501d8176a5d92c0000240c015780e8196b
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22448346946) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22906673757) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x76055580e56080e8000e000075581a3a06955553955603950e038000c0000c0000), (unpackWindows 6 3 6 0x1576401575d92c0007000140000), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2175010049) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22448346946) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22906673757) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 731901537
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0340f13ff3ffc00c43f1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c323cc800e3f37fcdfc34ccdf334032
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc333c38cce3f3bc33
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 731901557
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 731901577
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf33430d0034c0df034f0d
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e00c8c323cc8c0e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33f338fceff3bc33
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 731909217
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf333c38c333038032003830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2011917217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c43f103c3cf000c3c30fcc03f0
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfce30ccf330c38f0e00c800e3038cce
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 3291917217
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0038c0e30ccccd00c3c3003c4032
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 4571917217
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8032c0c8c32c3c4ccd00c3c3003c7ccd
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30cfc33003b00e3038c0f
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 8411917217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10971917217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 16091917217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330cfc00e303bc0e33c4ccd00c3c3003c4032
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 17371917217
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8032f0c8ccd00c3c3003c7ccd
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc330038c0e30cfc3f
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 21211917217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc4ccd03c3cf000c3c30fcc3ff0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f38c333cccf0e0038c0e0c38cce
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22491917217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23771957217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cfd3ff4032f3c3ff000c3c30fcc00f1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff3f38c330c38f0e3338f33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 731973257
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43cc03c43f1f3c03f000c3c30fcc3ff0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccccce3f38c33303830e3ff40320038f0e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 731973277
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f3f70f133f4032ff333cc3f33c0c00c3c300f300f1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33033b0cef0cc00ec038f320ccb332fcc8c0e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 731973397
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfdffc03cc03c7cf00fc3f3000c3c3033c0ff0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccccce3f38c33303830e3ff40320038f0e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 731973457
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380f100c3c300ff0cfd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 731973477
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0ff00f133f7cf000c3c30fcc3ff0
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccfce30ccf0e0038c0e0c38cce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 731981217
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333338fce30cc30e00c800e3038f0e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 731989237
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4ff1ffc43f133c7cf1cfc40f1cf33fccf333f0c03330cc0f330f1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3bc0e0c3b00efcc800e303b332f0c8332c0c8ffdfff403230c8f32
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3ff3b3ce3f3bccefc38cce0f38c33
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 731989277
noncomputable def c251tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaeb89de702abac2779c0aaeb79de702aba80779c000000000602aba800018001ea0002682aba82779c0
noncomputable def c251tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaeb884dd72abade1375c01eb884dd72aba801375caaeb8862702aba800375c01ea004dd7007ade1375c
noncomputable def c251tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936379902400) c251tllll c251tlllr
noncomputable def c251tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf784ef557558003bd5000e004ef54000000328101eb0c42782abac3109e03d56000ef5407acef09e001ea3bc2782aba8ef09e001eb0c4dd72aba8ef375c01eb3bcdd72abacef375caaeb0c4dd72abacef09e0
noncomputable def c251tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899020636) c251tlll c251tllr
noncomputable def c251tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d573bcef557558ef3bd53d573bcef55755e213bd55d57784ef54003e213bd53d57884ef54f558ef3bd5
noncomputable def c251tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9de079757000040e0000002185800043103825d570c4ef54000010c38200013bc0e08002800040e
noncomputable def c251tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813717973) c251tlrll c251tlrlr
noncomputable def c251tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaea00216eaabae21882e01ea00216eaabade1882eaaeb89de0b807ade1882e01eb88620baabade7782eaaeb09de0b807ade7782eaaea01de0b80005e1881e0001886207807a807782e01eb09de0b807ae27782e
noncomputable def c251tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69695518) c251tlrl c251tlrr
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053842029525) c251tll c251tlr
noncomputable def c251trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eb0c216e807acee85baaaeb3ba16e807a8ee85baaaeb78216e807ae2085baaaeb88216eaaba8ee85ba
noncomputable def c251trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5d0c411397574ef044e3d5d0c411397570ef044e3d5c0001139757000044e3d5c3bc1138f574ef044e
noncomputable def c251trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936351524282) c251trlll c251trllr
noncomputable def c251trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d563bc31580038ef0c563d563bc3158f57621844e3d5d78611397575e1844e5d5d8861138f57627744e3d5d79dd1397575e7744e3d5d09dd139757007744e3d5c09dd139757027744e5d5d09dd139757627744e
noncomputable def c251trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054146524238) c251trll c251trlr
noncomputable def c251trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d563bc2a8cf558000aa35d560002a8cf55c310c563d573bc3159755cef0c56000f0c43159755c310c56
noncomputable def c251trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5609dea8d7558077aa33d5609dea8d755c310aa33d573bc2a8d755cef0aa33d570c42a8cf558077aa3
noncomputable def c251trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514862243) c251trrll c251trrlr
noncomputable def c251trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf8862b0c003e277ac3000f7862b0c003c277ac3000e0022acc0038277ac3000f79deb0cf55e218aa33d577862a8d755de18aa33d5789dea8d755c277aa33d5779dea8d755de77aa35d5789dea8d755e218aa3
noncomputable def c251trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813078691) c251trrl c251trrr
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022299222) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32981943738) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x18862f0c6277bcef09dc13b807786273bcc779e213bc26004e1884ef01de000200018000), (unpackWindows 6 3 5 0x2aba80f55d567aac0038000), c251t⟩
theorem c251tllll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tllll.values = true := by
  decide +kernel
theorem c251tlllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlllr.values = true := by
  decide +kernel
theorem c251tlll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936379902400) c251tllll c251tlllr (by decide +kernel) c251tllll_closed c251tlllr_closed
theorem c251tllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tllr.values = true := by
  decide +kernel
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899020636) c251tlll c251tllr (by decide +kernel) c251tlll_closed c251tllr_closed
theorem c251tlrll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrll.values = true := by
  decide +kernel
theorem c251tlrlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrlr.values = true := by
  decide +kernel
theorem c251tlrl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813717973) c251tlrll c251tlrlr (by decide +kernel) c251tlrll_closed c251tlrlr_closed
theorem c251tlrr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrr.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69695518) c251tlrl c251tlrr (by decide +kernel) c251tlrl_closed c251tlrr_closed
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053842029525) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trlll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trlll.values = true := by
  decide +kernel
theorem c251trllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trllr.values = true := by
  decide +kernel
theorem c251trll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936351524282) c251trlll c251trllr (by decide +kernel) c251trlll_closed c251trllr_closed
theorem c251trlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trlr.values = true := by
  decide +kernel
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054146524238) c251trll c251trlr (by decide +kernel) c251trll_closed c251trlr_closed
theorem c251trrll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrll.values = true := by
  decide +kernel
theorem c251trrlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrlr.values = true := by
  decide +kernel
theorem c251trrl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514862243) c251trrll c251trrlr (by decide +kernel) c251trrll_closed c251trrlr_closed
theorem c251trrr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrr.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813078691) c251trrl c251trrr (by decide +kernel) c251trrl_closed c251trrr_closed
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022299222) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32981943738) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 731989337
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc00e303803233f4ffd0cc8f0e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 731989357
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333cccc0e3c383323ff403200380ce
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 731989377
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf33038f0e00c833200383ce
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 731989437
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7ffc03c7cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccfceff38f33fc3830e3c38c0e0cc800ef0383ce
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 731989457
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f43cfdfc0f7fc3dfccf4f0fc3f3f0fc30000c0f0303ccc000f1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc33f33f33803ce0c0cc3c0e0cc38300e03cc8000e03038f0ce
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 731989477
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc33f3fc038300e3c03803ce03cc830fd000c8f0fc000c0f030003c4000e
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 731989537
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f10ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc3ce3f38f333c38c0e0c383323ff40320038cce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 731989557
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccc3333ccc0e0cc800e0f38ffd03c4cfdf3f0030f0c3c3cfff0032
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 731989577
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffdf3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33f38c333cccf0e3338c0e0cc800e0c383ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 8411997217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc333cccc0e00c800e3c38cfdffc00f1fcc0030f0c0330f3c0ffd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 9691997217
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff403230f4f3d33f7ff00cc7f3000c3c30f3c00f1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcffc3c0cff33cc333cccc0e3fc800e3c3bc0f
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 16091997217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0038c0e30cccfd00c3c3003c4032
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 17371997217
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c4cfd3ff7cf000c3c30fcc3ff0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc333ccccce303830e3c38fce
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 18651997217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fcc0e00c800e33f4030f0c00f1f3f4c33
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21211997217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc4cfdf3c03f000c3c30fcc3ff0
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f38c333cccf0e0038c0e0c38cce
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22491997217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f38c333cccf0e0038c0e0c38cce
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1051877257
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3800d0c3403203300f100c00f00fc03f1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3333ccc0f33f380330c38f0e3338c33
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2331845357
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc0f3038cf2003bc0ef3c40f133c40cc00c30300cc4032
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 4891845357
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcbf331003c40331000c000ccf0330f331
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03f30333c03c300e0c3cbf0f2000383033
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11291845357
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00e3038c3303c403200c00cc0cc4cf2
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 12571845357
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303803233c800e0cc40f100c00f003303f1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003cc0ff03cc333c38cce00ccf33
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 24091845357
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3ccfc3f333830e3c38c33003803233c833100c00cc03c4c0e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 25371845357
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e33c8ff200380f10fc40cc00c03f00cc4032
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f3f0fcc333338fce3ccff3f
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1051901437
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037ffc33f3cfc3ff0031
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff3403230cbccd3c37f0d3334fcd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1051989437
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 6171845577
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c277tlll c277tllr
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bcce0f3bf0e0c3b30e3c38cce
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c277trll c277trlr
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15131845577
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ccf333c38c0e0c38cce0fc80f100cbf3c00c3c3c03f000e
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2395901217
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc0f3038cf2003bc0e0334cf1f3c433100c303003c4032
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c280M : Machine 4 := unpackMachine4 15195901217
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c40331fcfc3fff0000c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cd3c3343ccd3f3343f0d00334330d03034030d03c3430cd
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03830330f3c8000e0c03833320fcc830323ff3400320f0c830f2
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f3ffccf03f3f0fcf0f33f3ccf3330f0ccfc333fcccf3f3
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 7772645257
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f10fc40320c3003100c03300030331
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce030c0cf0c38f0e3fc800e3038cce
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 10332645257
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c3200c433100c000c0c300f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce030c0cf0c38f0e3fc800e3038cce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 11612645257
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f3203c43f100c830c00c43f000c00f00030331
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cfce0c0c0c30c38f0e3fc800e3038cce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 20572645257
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f10fc40320c3003100c03f00030331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce030c0ff0c38f0e3fc800e3038cce
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21852645257
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83f100c8c3200c433100c000c0c300f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce030c0ff0c38f0e3fc800e3038cce
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 92693437
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3803203343cd003833c3fc003c3cc003030c033033c00f1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 92709437
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c383320f3403200380f100f033c33c003030c0f303fc00cd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 92717437
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ff000f033c03c0cf000c0c303cc03f0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccce3f38303303830e0f340320038f0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 92773437
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403c0cf00f133c03f000c0c303cc0ff0
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c38cce3f38c0e0ff4032003830e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 92781437
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100f033c03c4cf000c0c303cc0ff0
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c38cce3f38c0e0ff4032003830e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 92789437
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 7772645457
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ef0c800ef0380f133c433c00c003c30c4032
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 10332645457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23fc4032f0c8f3103c433c00c003c30c4cf1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380c30c38f0e0038c0ef03bf0e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 11612645457
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803233c4ff1f0c8c313cc403c00c03300cf00f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 23132645457
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf323fc4032f0c8f3103c433c00c003c30c4cf1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce030cf0efc38c0effc800ef03bcce
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 92645497
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c00e303bc0e03c4cf100c303000f0032
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 156733237
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e030c00e03f403230380f133c4c3000c3030303003d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 14364693217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e00c800e3c380cd3fc00f13cc003030c033033c03cd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 14364709217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcc0e0cc800e3c383cd03c40cd33c003030c0f303fc0032
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14364717217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0c0c0c3033403200c0c3003c400e
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 14364773217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380c300fcf0e0038c0e0c38cce
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 14364781217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cf000c0c303cc0ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380c300fcf0e0038c0e0c38cce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1756645497
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303c3cff03800e30380c300c80f133c40fc00c30300cc4cf2
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 14556645237
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c40331003c4c0f130030300c000c30030300c030cc
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf00e0030c00ff30038300e0c0c830f20003b300e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 14556645477
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30ffc00e303bc0e03c403200c0cfc0cc4cf2
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 732645237
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e03c4cf100c30303030032
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 10972645257
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f13c33f0c00c0c0cf033031
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23ccbf3233c8332c0c8c32f0cb332
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3c3bf0e333830ec038c0ef03b30e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf333fccf0f3c0cfc3cccf3f3cf0cf
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 22492645257
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031000c0300c0f030cc31
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cb3f32cc3cb3c320ffc40032cc0cb3332
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c308tll c308tlr
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcccff30ffc00f33cf38ffce303fcf0ce0cc383f0e0303b3ff200038300e0f038fcce
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 732669297
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0cdf033400323c033f00c000c330300c03000f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3ccc0330003b000e0c03bc033
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 732693297
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c43c0c003c73ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc33333cccc0330cc383f0e330cc0c0e00038300e33f340ccd33334c3cd000c83c0e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 732773297
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c0fd0f0333ff00c03000f103fc033f0ccfc33c30000c33030cfcc03ff0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc00f3300cc33ce0ff38cc330f038000e0c038003203ff4cffd030c80f0e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 732781297
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd333f433f10c0303c0c003c43ff1
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c312tll c312tlr
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc33333cccc0333cf38ffce330ccf0ce0cc383f0e03038003200038300e0f038fcce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 732693437
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30038c0e3c38fcd03c4ccd0f34032
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 732709437
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30e3c3800e3f3403230380f130f0f3cf3c0030f0c3f30ffc0ccd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 732749437
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e03c4cfd00c3c3030f0032
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 732773437
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc00e303bcfd03c4cfd00c8ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 732781437
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3c03c43f1f3c3ff000c3c30fcc0c3c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c38cce3f38c0e3ff4032003830e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 732789437
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e0f3800e3ff40320cc8c0e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 8412645457
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4f3c00c0c3c0cf3f3c
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0f3333cc0e00cbc32003bc0e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 10972645457
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc32ffc4032fccbf3103c4f3c00c0c3cf0c7cf1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf03ccccff33ff0ef33830e303bc0e3c3bfce
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23772645457
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff20cc8032f0cbf32f3c7f3103c4f3c00c0c3cf0c7ff1
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fffce03cfcff0f3bf0ef33830e303bc0e3c38fce
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 8412645477
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8032f0cbf320cf0f3c00c033030f00f1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3cc0e3fcbff20038f0e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 21212645477
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200cbc32fcc83fc00c0c3c3cf00f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f380f333fcf0e0038c0e0c38cce
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 732693497
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c3c3030f033c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccc0ef334032003bc33
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 732709497
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c334fccd0f0f3fff00c0f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccfc330fc38f0333cccc0c0e0f038000e3ff3400320c038330e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 732749497
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038cfdf3f4c3c00c3c3003c4032
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 732781497
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff40ffd3c3f400f103fc4fcfd0c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33003ccf0330cf383fce3f0cc300e0f0380c323fff40032000380f0e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 732789497
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f4fffd0f0f000f13c3f7f3f0fffc3fc30000c3f030ffcc0303c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33003cc3fce3c0ccfc330f0380f0e030c8000e0c03833ce
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 796653217
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e33c4c0d00c303003c4032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8476661217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33033c000e000cb30320c038300d00c34c031000c03330003c40ccd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21276661217
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc400f1033c40f3100cc4c33133cc40c31000c4c03103fc0003000fc033f00ffc0cc31
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0c80c320f0c8303203f340032cc0c80ccd03c3400cd0f034000d0c0340c0d00c3403cd
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc380c0e0f038000e0ffcb3ff20c03833f20f3cb3cf20c3cb33320fccb3f32cc3cb33f2
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff333fcc0ff033fc03ff003cc33ce0ff3830ce03c383f0e0f33800ff
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 14876717217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300ffc0e0038c0e0cccc0d03340f100c0c3033c4032
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 796733237
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3303bc0e00c8cfdf3f400ef3c40f133c7c3000c3030f030c3d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 796733337
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f333f4032003bc0c03c400c00c3c303030c3d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 796733377
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320038c0e03c4c3d00c3c30f030cfd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 796733537
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03ccf0e303830e3338ffd00c8f3d0fc4c3d33f400e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 796733577
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0e3338fce0038c0e33f4ffd00c830e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 796773397
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc00e303bc0e33c4c3d00c00cc03c4032
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 796773437
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc00e303bcfd03c4c3d33f4032
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2204645217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0ef0380f333c403200c303003c400e
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 3484693217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cc0cf3c038000e0c03800f3000c830f1c0034c031000c0c030003c73032
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 3484773217
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10cfc4cc3130cc4cf3130fc0cff0000c0c0f0333c0c031
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032cf0cb03fdc3ff40032c3cf700fdc00f70c3dc0cf70cfd
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e0fc38300e030383c0eccfcb3ff2cfccb30f2cf3c8000e
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf003cc300f3f338f3ce3ff383c0f
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 8604645457
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccff03800e30380f300c80f133c433c00c003c30c7c32
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 15004709217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc30e0038c0e3c38fcd03c4ccdf3c0030f0c3f30ffc0032
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 15004749217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0ef0380f333f403200c3c3003c400e
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15004781217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f133f43fdf3c3ff000c3c30fcc00f1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f380f330fcf0e0038c0e0c38cce
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15004789217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcf0e0cc800e30383ce
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21404645397
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc380320038c0e33300f100c00f003303f1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf3333833303ccc3f
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173
