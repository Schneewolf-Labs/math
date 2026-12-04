import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c0M : Machine 4 := unpackMachine4 1034268657
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00ef034ccdcfc4ff1ffc7ccd
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 10828828657
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0030c03f0003f00380003f000c00f13c334303c000c3f0303c0c4000e
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3f00), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1036988657
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c03bc0dcfc4ff1ffc4ccd
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1037148657
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1f3f0031f0c70f030f3c3000c0c3003c0cfc
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033f33700200380cdc337ff1cfc4ff1f034ccd
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1037308657
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00ef034ccdcfc4ff1ffc7ccd
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1037468657
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c03bc0dcfc4ff1ffc4ccd
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1037788657
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f3f3c3103c70f030f3c3000c0c3003c0cfc
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cfccdc00800e03370cd3fc7ff1f034ccd
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1037948657
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc30c7c31c3c0c3c00c3c3003c0cfc
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccdc00b00effc7c0d0fc73f13fc4ccd
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1038268657
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcf0c4c3c03f00f000c3c30c3c30fc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c00b00e00cfc0d3337ff1cfc4ff13037ccd
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1038588657
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f3f3c3103c70f030f3c3000c0c3003c0cfc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cfccdc0c800e03370cd3fc7ff1f034ccd
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1038748657
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc30c7c31c3c0c3c00c3c3003c0cfc
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccdc0cb00effc7c0d0fc73f13fc4ccd
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1038908657
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc32f0cb00e3337ccd3fc7ff1f037032
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1039068657
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcf0c4c3c03f00f000c3c30c3c30fc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccdc0cb00e3037c0dcfc4ff1ffc4ccd
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1039548657
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4cfcf3f3c31c3c0c3c00c3c3003c3c3c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00ccccdf3370323fc7ff1f3c43f1cfc7c0d
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1039868657
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc0ff33fcfff0c3c33f00f000c3c30c3c3cfc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0cb00e00cfc0d3334ff10fc73f1ffc7ccd
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1167548657
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c3103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf03203cb0f2f034ccdcfc4ff1ffc7ccd
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 2508828657
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3003830cd003c700f1cc33703fc30ff0303c000c3f03000ff0f031
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfc3f3ccfcff3f3f33f33cfcfc0f3c00ccc0f30cfcc0fcf
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 5068828657
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x316c00f5b6e00215dd6db805600f5b4e65b00002c7b16c0000b1e85b003d6db800000032810152000dc54002800048c00000000600a92800018001520000a04a97000050e
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5dd76cc05480f59bb0001baee05c0029eb36272a5c001eaac0006ce738300015d9ce0ed8b0000383c5b15dd6db92e500003830000739ce0c0006ebb383
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296825469806) c17tll c17tlr
noncomputable def c17trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x207aeeb6d96c1ebbadb85b0001eb6f16c0007adb01587aeeb6c10b6ebbc57b62dbaef15c10b1ebbc572b2c001f15ed8b0007c57b62c7aef15d96c0007adb
noncomputable def c17trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x42d5dd778ed8b5775de3042c03d778ed8b00f5de32b2d5dd778e16c6ebbadbc5b1baeeb6c0086ebbadbc5b07aeeb6c0566ebbadb65b1baeeb6cacb00f5de3
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296765987547) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91708867) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ebb3d775dd407ad767d9ce739c0038000), (unpackWindows 12 3 5 0xc5b10b6196c5b16042c5658008152e015802a40028000), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296825469806) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trl.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trr.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296765987547) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91708867) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 8908828657
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x548003815001e7acfac4054800028103df59b1fd1ef7d66c7f40000000ca040fe80f5bcc7bfa03d6f30002800048c00000000600a928000180000159b1e50007d66c7f4
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fdb80f59e3edf0001ebac0fe9eb365f2a60001eaac05480f59c37bfa7acd97d3050000383be340000e0ca98000050e7bde7acfac5fdb8007c55edf000034780029eb3627
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66469969585) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7acc0038000), (unpackWindows 11 3 5 0xf7f40fef6f87f6e54c1ef781ef001e02a40028000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66469969585) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 11468828657
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3fcf00fcf0033f03ccf3f3f003800f13c334303c000c3f0303c0c40f0e
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15308828657
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334f031003c4f3fc000c3f0300c0f3f3fc
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3f3f003b0033f03cff3f3
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16588828657
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cdc03c430cd3c33430313c0c7f030000c0f0300c0f000f1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffc3fff3cfcf003f03ffcc0f3f03cfc0cef0038c0cec00cc33f3
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3c3f0cc00), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 21708828657
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e603f53700f7e6ad7cc7bdf9ab5f3000066ad79400000000600a928000180000a0001230007e6ad7cc
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bde7cd7cd40079f35f3503de7cd7cd4000000328103fc03f6fa1eff00fdbe801520000a040548003815
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128559985884) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c140000e0c0ff00f9d567bfc03e7558a98000050e001e7ede7e40f79fb79f97bde7ede7e669f0000d1e
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cd203e6bedfed0007ee79a7c001f3aca980007cab000a7cd5a9c0f99f356a77be67cd5a9c05480f9ac3
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369289261955) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144396672885) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfd01f27cd40038000), (unpackWindows 13 3 5 0x3dfe03fd34f9ef981f32a60f7bc0f7800f7cd202a40028000), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128559985884) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369289261955) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144396672885) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 22988828657
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x739c7aee7e40071ebb9f9039c7aee7e5ce7562d74d001d58b5d340e7562d74d74fa001ed54054800371501520000a04000000328103a603d7bb000000001802a4a0000600002800048c73a603d7bb0000562d715
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ce99eb16f79f6c001eb8c0e99eb16f773bc03d771c05480f58bb03bc03d771dd3e80f58db000a7ac5a9d2e50000383edb00000e0c0e71eb1f369f6c00030780071eb1f36739c7ac7cd8a970007aab
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727728522510) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 11 3 5 0xe9f67db39d303a6e7380e7152e001c02a40028000), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727728522510) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1050268657
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030f03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0343f1cfc4ff1f0c40f1f3f0ffcfff30f1
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08c02f0083023f37fcdf3343cdcf37002
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f30f3b3cec0380cec338033
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1307068657
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c3c00c3030f0c3c3c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc023337ccd300b00e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 7707068657
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc02f334c02c0380f130c7c3130f0030f0c003cf0f0ccd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 15387068657
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc038c02f00803f3337c3103c4c3c00c3c3030c7ccd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 16667068657
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ff00e300bc0200fc0f13334c3c00c3c30f0c7ccd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1308668657
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00ef334c32f0c80cf
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 7708668657
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1f0c4f3cfcf3f31f0f3cf030f033000c3c30fcc033c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc33b00ecc380cf3cc8c32f0c8fcd3337ccdff37f32
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 14108668657
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc038c32f0c80ff3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 20508668657
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433fc3c0c4303c000c3f03000fc003fc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ffc00e003fcf0320c334f0cd0c0c8c00e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 478108657
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00fc00e0000c30023c334c00200038300d3c0c400f10c0f000300c0c3f030000c400cd
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 479708657
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3ff30fcfc0303c0f0c3fc30000c03030fc0c03f30
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33343c0d00334f0cd3fcc400f13c0c40c313f0c4300d
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3038000ef00380c0e33cc830f23ff34c032330c83cf2
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030300cfc0303c0c0003f3c3803cef0f38f003
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1820828657
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00e0c038f0033c0c400f1000c3f0300c0f0f0cd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 8220828657
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00e0c038f0033c0c400f1000c3f0300c0f0f0cd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 22300828657
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc00e0c038f0033c0c400f1000c3f0300c0f0f0cd
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 10844828657
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c000ef003800033c0c400f1000c3f0300c0f0f0cd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 23644828657
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f334f3313c0c4fc31003c7f0f00c0f3fc30000c3f030fccc03c3c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc03030300cfc033cc0fc0ce0000fc30ef003bcc0e00338f003
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1053468657
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcf0c4c3c03f00f000c3c30c3c30fc
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c00b00e00cfc0d3337ff1cfc4ff13037ccd
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1054908657
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f103f30fc00c3c3030f0cfc
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0cb00e30cf032f034ccdf334c32
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1055068657
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c3c3030f30fc
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cfccd3037c0d3337032
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 3740828657
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc00e0c338f0333c0c400f1000c3f0300c0f0f0cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 8860828657
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331003c4f0310c0f03c3c3f0c7f330fc3c00c30000c3f030ff0c3fcf0
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33300c3cf033f33383cce3f0cfc30ef033bc00e3f334f3cdf303830ce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 16540828657
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f031003c430f13c0f3f03c000c3f0300c0f0f031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03300cfc333f3c33bf0cefc337c00e0c338f033
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2524828657
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc33f33700e30cc0cf
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 8924828657
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1f0c4f3cfcf3f31f0f3cf030f033000c3c30fcc033c
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffccfc333ccc0cfc33b00ecc38fcd3337ccdff34c33
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 11484828657
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cd3c334fccd3ccc4f0313f0c400f10c0f3f0f0ff3c3fc30000c3f030fccc03c3c
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf00fccf333003cc0ff3030cfccce3c0cfc30ef3038030ef0338fc33
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 15324828657
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cf00e30cc0ff3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21724828657
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433fc3c0c4303c000c3f03000fc003fc
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf033003ffc00e0c334f0cd300383033
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 23004828657
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc03f303fcc033303338f033033cfc00e3c33403cd3c0c40030fc0c0303c003c400ce
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 24284828657
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc30ff033ccf03303ccc03f3f003800f13c334303c000c3f0303c0c403ce
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1066268657
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf3c0c3c00c3c3033c3c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3e03fb0fe300bc02cf34fcdff3703e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 9003068657
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c4c3c00c0c30f0c0031
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00fb03e003fccd03370cd3334c02
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 23083068657
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03f0ccfc333e3c30bc03e033f800f13c334303c000c3f0303c0c73002
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c57M : Machine 4 := unpackMachine4 20524668657
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd03f370fcdc03c4f031003c4f0cd0cff0f3f00c0f033f0000c3f030ccfc333fc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03fcf0ff30ff803fec0ff8c0ff0c3fbc03e3c0fb30320ff373fcdfc0cb30fe
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 23084668657
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f8f0fefcfcbf0323cfcbc03efc33400f13c334303c000c3f0303c0c73032
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffff0fff03fcf0ff0fffc3ffe3fffbf3fe0cff8f3fe03ffbfffe
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 9580828657
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c4c3c00c0c30f0c0031
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0f8c03003fccd03370cd333403e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1069468657
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f133f3cfcf0c4c3c03f00f000c3c30c3c30fc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccdc00b03e3037c0dcfc4ff1ffc4ccd
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1070268657
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c3c3030f30fc
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cfccd3037c0d3337002
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1071868657
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c73fc3ff3ffc03f30fc00c3c3030f03fc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0f8c3333cfccdc3c4c0d3337032
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21740828657
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33430cdcc33400f1f0ff0f031c03c703fc0c0f003fcccfc00030fc0c033f03cfc0c3fc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fff03fc30ffcc0cf03fe30ff8c0fff00fb3fcd300fbcfcdc3f34cfcd0ff3403fe
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 51228657
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff10fff0303c0cff0f0310ffc0f3f003fc0f0f0000c3f0300cfc0fff0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffbcffef0ff803fe30ff80ffe303f8ffcdf00f80fcd0cf34f3cd0ff37c0fe
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 20538268657
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff03ff03ffc0303c0cfc0f3f0000c3f0303c3c00ff0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf083fcd3ff34f0c20cf34f3cd003c40ff13c3340fcd
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff803fe30ffbc3fef00f8c0fe03f083fc23ff0bc0fe
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff3ffbc03f303fcc3ff
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 2619068657
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc0f8cc2f30830f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 7739068657
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0fc3c0fcf0ff3c3f330ffcc00c30000c3f030ff0c0f0f0
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd3ccc43f313fcc4f0313f0c40c3cfffc0303c0f0f03331
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fbcc3e3cf083fc23ff08f0c23f3083fcd0cf34f3cd3ff3433c2
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3f0f33ffbcffe0cc3fccfe30ffbc0fef3cf8c0fe333fbc3fe
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15419068657
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcc2f334cc2c0fbcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 16699068657
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcff03e330bcc20cfc0f13334c3c00c3c30f0c7ccd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15420668657
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffff03e33cbcf20ffc0f13334c3c00c3c30f0c7ccd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20540668657
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcd3cf343fcd3c33400f103fc433cd0fff033fc03ff00ff0000c3f0300c0f0f031
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3ffff3ffbc3fe33ff833fff03fbc03e303f83ff20cfc8f3f23ffc8c3fe
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 20796828657
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff03ff03ffc0303c0cfc0f3f0000c3f0303c3c00ff0
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f83fcd3ff37c03e0cf34f3cd003c40ff13c3340fcd
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cf0c30cf0cf3c303ff8cffe00ff8c3fef0ffbcffe
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03ff3ff0fc03f303fcc3ff
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 444828657
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330cccd33c7cf1f337c313cf3f3cf0f0030f0c0c3c0cf00f1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 510108657
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc0303cfcfc3fcf00cfc03ff0fc3c3ff300c3c3fc30000c3f030fccc03cf0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd3cf34f0cd0cc343f0d3f3340f313fcc403313c0c4fc313ccc400f1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3e003fbcc3ef00f80c3ef0cf8ccc230f083f023ff34330230308cfc2
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33ff0c03c33c30cfcc33cf0c0ffef3ff803fe033fbccfef0ff800c3
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 511708657
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d3c0c40f31003c43ff0000c3f0300cfc0303c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0ffe3c30fc03e03f34c0f20cfc803fe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1852828657
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd0c3c730f1003c4f031fc0c700f130cf0033cc0cf0303c000c3f0303c0f3c33c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccfcf33cfccff333f0ccf3333c3ccffc30ff33e3c30f333ef00f8333e3ccf80ccf
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 8252828657
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c430f13c3c7f031fccf0f031003c4333cfc0f0033c0c0f00030fc0c003303c0f0f33c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc30ff33e3c30c0ccf0ccfbf0cdf00fbfcf10f3c4fcf13c334f33e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 14652828657
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f13c0c7f031003c4333c3ccf0303c000c3f030fc0f3f33c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fff0c3033fc3cff3ccfbf33efc337c03e0ccf8f0c3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 17212828657
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03e0ccf8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 18492828657
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f033ffc03e0ccf8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 21052828657
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fcf0c33f30fc33e3f337c03e0ccf80ff13c0c400f10c0f00030fc0c003f00cff0f0cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3196828657
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff30f03e330c30f33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 8316828657
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0fc3c0fcf0ff3c3f330ffcc00c30000c3f030ff0c0f0f0
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd3ccc43f313fcc4f0313f0c40c3cfffc0303c0f0f03331
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333fbccfef3cf8c0fef03fbc03ef30f83fcd0cf34f3cd3ff37c33e
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3f0f0ff0cffc30cc3cfcc30cf0fcffef0ff8cffe3c30cf3c3
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 10876828657
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd003c4f0cd3f334f3310f0f0f0313f0c4ff31
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffef03fbccfef0ffbc33ef00f80c3ef30fbcf3e
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3cf0cffc30cc3cf0c30300c03030030cfcc3
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 15996828657
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccc3f33703ef30fcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 22396828657
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c3340ccd3f334ff313c0c4fc313ccc400f1
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffbc0fef33fbc3fef0cf80f3ef00fbcc3e00cfbcf3e
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0cffc30ccfc0cc30300c03033c30cfcc3
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 23676828657
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd003c4f0cd3f334f3310f0f0f0313f0c4ff31
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffe033fbccfef0ffbcf3ef00fbcc3ef0cfbc0fe
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf0cffc30ccfcfcc30300c0f033c30c03c3
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 8572828657
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333f03ef3c4ccdf337c3e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 21372828657
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffcf333ffc3ef33703e33cc0f1fff3c310ff0030f0c0c3c3ff0ccd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 22652828657
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf3400f103fc4f0cd0cff03ffc000c3f0300c0f0f031
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8f0fefc3f803fefc0f8c0fe0ff34ffcdf00fbc0fe
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc3ffe3fffbfffe03ff8cffe0cff8f3fefcffbcffe
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3ffccf0ff3cfcc0ff30ffcc33ff
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 11196828657
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c4303c0f0f0f031fccc3f0f0000c3f030ff0c3fcf0
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3ef00f8f03e030f8f3cd003c4f0cd3f334003e
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfccf0f3033ccfcf3f03fbccfe00cfbc33e3ccf800f3
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0c33ff0cf0f33c330ffc03c3c0fff03ff30f
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 23996828657
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff03fcc0ffe3c3cff03ff00f800f13c334303c000c3f0303c0c4f0fe
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1084828657
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfccd03c4ccdc0f8ffcfff0c3c00c3c300ff3c31
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1148828657
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff34ffcd3cf34f0cd0cf340fcd003c43ffc3c0c4303c000c3f0300cff00ff1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffccfff33cfccf0f30cfcc0ff333ffbc3fe03ff803fe303fbc0fe30ffbcffe
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8892828657
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29f604cead0002cdb059c000b36c16b0002800038c00000000600a728000180000136c0600002cdb038c
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15699b77040538003715014e99b7704000000328129f60bcead0abd82f3ab4014e0000a040003603281
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738064546484) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd700002e98a77000048e000a04cda78fba8017c4d015779b7704fba8009c4d5eea00271357ba8017c4d
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15779b61bd7ba80179e3014f79b61bc05380099bb2af60bcdb5b75c0000bde000099b605cfba80179e3
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720886511318) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22513376705) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2e0bcc099cdb0bcda99b40048000), (unpackWindows 8 3 5 0x2af653ed7ba9f750156029c0028000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738064546484) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720886511318) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22513376705) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 15292828657
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f303ffcf0cdf00f833fe0cff0f031000c3f0300c0f000f1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17852828657
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03e0cff8f0f33c0c400f1000c3f0300c0f0f0cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 19132828657
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fefcffbf0fef00f8f0fe0cff800f13c334303c000c3f0303c0c7f0cd
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffff03f3c3cff0f33c3fcf3ff
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 21692828657
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3cf34f031003c40ff10c0f033fc000c3f03003fc03ffc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0f33cfccfff30cffbcffef00fbc0fef0ff83ffe
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 22972828657
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3400f103fc4f0cd0cff03ffc000c3f0300c0f0f031
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0f33cfccfff30cffbcffef00fbc0fef0ff83ffe
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 3836828657
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e0f34ccdf3373cd03340f1c3c4c3c00c3c30f0c70cd
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3fcfff3cf3fcf30fcf0f30ff80f333cf3f3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 11516828657
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3c0cf303cf8f0f300fcc00f13c334303c000c3f0303c0c7c03e
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 16636828657
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0f8cf30ffc0f13334c3c00c3c30f0c7ccd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 21756828657
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcd3cf343fcd3c33400f103fc433cd0fff033fc03ff00ff0000c3f0300c0f0f031
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff3ffccf3f30ffcc33ff3c3cccffef3ff8c3fe303fbc0fef0ff833f3
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 23036828657
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cffc0ffef00f803fe3c3cc00f13c334303c000c3f0303c0c40fcd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 24316828657
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cfffc03e03ff8f0f33c0c400f1000c3f0300c0f0f0cd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 3268657
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c70f030f3c3000c303003c3c3c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc38c0ef03830ef034ccd0fc4ff1ffc7ccd
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 6468657
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef33430ecc380f1c3c4c3c00c3c30f0c4ccd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1290308657
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 7690308657
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc38f0efc3b0c23337ccd030830e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 15370308657
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0efc3830e030b0c2cc38ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 21770308657
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 23050308657
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c3bf0e0c380c2c30b30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 75108657
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c4cfc30f3c3c03c0030c0c3c30c3c3cfc
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030c0cf03300cf0efc3bc03f03b0c2303b0023337ccd030830e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 139108657
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0ff0e0c3b30e3c38303
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 203108657
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030c0cf033c3b0c20c3bf0ef3340f13334c3c00c3c30f0c40c2
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 395108657
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c2ff370023337ccd3f37302
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f00c3033c0ff0ef03830e3c38c03
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 459108657
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3cfc30f3c3c3cf3f30f3c3c3000c0c303cc3ff0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d033400d3037c0d03c7cf100c7c31fcc7ff1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2000b002f334fcdff34302
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0cc03f00c3033c3bf0e303bc0e0c38003
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 523108657
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383c2cf0800ecc080c2000b0020c0b0c2
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f00c3033c0c0030c38f0efc38c03
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 715108657
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337cf1ffc7c0df0c7f31fcf3cfcfff00f1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b302030b0c2ff37002f3343cd3f34302
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf33fc38033f03830e3c38c33
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 779108657
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccf0e030b0c20c3bf0e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1035108657
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c343f1ffc4c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2cc080c2c308002c008fcd3337ccdff34302
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc3333c3bf0e303bc0e0c38033
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1099108657
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf037f0d0337cf1f0c7f3103c7ff1
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0c20f0b3c20c0b3023f37fcdc0080c2
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0330c38f0efc38c33
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1163108657
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333303338033300c380cc233308330e0030800f13c334303c000c3f0303c0c4c0c2
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1291908657
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fcc38f0efc3b0f23337ccd03c830e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 7691908657
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cf0efc3830ef3340f2c3cb30e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14091908657
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3c3bf0e0c380f2c3cb30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15371908657
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3c3bf0e0c380f2c3cb30e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 76708657
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33403230340f1c3c4ccd30c40fcc3f003c00c3c3030f3c31
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3030f0c3cf0f30e3c3b00ec3c800e0c3bf0e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 204708657
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c800ef33403203c80f1c3c4c3c00c3c30f0c4ccd
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c3033b0cecc38f0efc380c3
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 396708657
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf13fc7ff1fcc40f1f3f3ffcf0c4cf1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2ff370323337ccd3f37332
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c33f0ff0ef03830e3c38cc3
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 460708657
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3cfc30f3c3c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337c0d0c34f0d03c7cf1f0c4331fcc7ff1
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb0320f34fcdff34332
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ccc3f30c3c33c3bf0e303bc0e0c380c3
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 524708657
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c83f2cfcb332ff370320cc80f2
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c33f0c0c30c38f0efc38cc3
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 716708657
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203c7c0d3334cfcf3f0c3c00c3c30f0f3c31
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f30c38f0ec3c8c0ef03bf0e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 780708657
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff33c3b0f20c3bf0ef3340f13334c3c00c3c30f0c40f2
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 844708657
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0e03c8032c0cb0f233340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f303ccccef338f0e0c3b30efc3b0f3
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1036708657
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccd0fc7c3103c7c0d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333ccf0efc3bcf3f03b3f2303b0f2c0c80f20fc830e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1100708657
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0d03c7cf1fff3c31fcc43f1
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c0c83320f34fcdff37332
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fc380f3f03830e3c38cf3
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1164708657
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23c3340032303c8f031000c3f0300c0f000f1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc00f30cfcc03ce00038330e003380fce
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 76868657
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30ff0e030f30ef33430e3c3b0f1f0c40f130f0030f0c003c30c4ccd
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 141348657
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f10037c3100c3c3030f00f1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30ff0e030f30e000b0020c38f0e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 142948657
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c400d3337c3100c3c3030f00f1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3bf0e030c30ec0c8c32f0cb30e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 205028657
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 205188657
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc334031f0c7c3000c0c3030f00f1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3bf0e000c00e0c38f020c0b302fc0b30e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 205348657
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 205508657
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 205828657
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c3030f0c3c31
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0e000c0c30c3b30ef3340020038f0e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 205988657
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x561581500016818a0405580038150000000ca04aecc2b0ad801560000a040005606281000b0b42a6000282b0a98000b0ac2a60002800058c00000000600ab2800018093320002a60aec82b0ad8
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7498000100c05700039432ba40ac2cc8ae9000060e000a01c1cb8002c2b0b3a00010ac0c08057561586593100000c080575616cc90001585a055d260006ca17498005619400042d0302
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94459925) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5616b42b585400ac2d085600ac00018000), (unpackWindows 6 3 5 0xae900ae749802ac0028000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94459925) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 206148657
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02f334002c0080f1c3c4c3c00c3c30f0c4ccd
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff0e000f0030c3b30ec038c0ef038f0e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 206308657
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030ff0e0c3b30e3c38003
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 206788657
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 206948657
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc38003030f30ef0c800e0c38f0e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 207108657
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3000cc03030cf0e003830ecc3bf0e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 207428657
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f3f0c3c33f00f000c3c30c3c3c31
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3000cf0efc3b0030c38c0ef0380323337ccd003b30e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 207588657
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 207908657
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030cf0e003830ecc3bf0e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1548868657
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5388868657
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30ff0ecc38f0e000fccdc3c4ccdf0c4030f0c0c3c03c430e
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 7948868657
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc380c3c30f30e3337ccd0c38f0e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11788868657
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30c003cc38f0efc3b003
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15628868657
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30cf0e0c3b30efc38ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 18188868657
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f0033c3bf0e000cc03
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 20748868657
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f3f0c3c33f00f000c3c30c3c3c31
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300ff003fc38003030c30ecc38c0e3337ccdf038f0e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c164M : Machine 4 := unpackMachine4 22028868657
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 24588868657
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 397348657
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfccc0303cfc0f03330000c3f03000cc0f330
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd033c4fcf1ff3c4f0f13c0c7f031003c7f0f1
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e003080cc20003bfccd033343ccd3f3340302
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f030c0cc33330c00c33cc3bf30e0000cc0c3
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 398308657
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7ffc3cf3f3cf3f3c31
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0eff34302303bccdfc340cd3334fcd
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0033c3bf0e000f303
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 398948657
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3f3300c0f3f03c00cc03330000c0f030fc0c0f330
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd033c4fcf1ff3c4f0f13c0c7f031003c7f0f1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3830f20f3c8f00e3f337fccdfc3340ccd0f3340332
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f030c0cc33330c00c33cc3bf30ef000cc0c3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 399748657
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0ffc0c3c0cc0f3000c0c30f0c3f30
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc7c31fcf3cfcfff3f31
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cc80f20fc8fcd0334ccdf337fcd
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0030c38f0efc3b303
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 399908657
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7ffc3cf3f3cf3f3c31
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0eff34332303bccdfc340cd3334fcd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f3033c3bf0ec00c0c3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 462308657
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43313cc7f3100c4c31fcf3cfcfff3c31
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30230383cd3f37fcd0334ccdffc7c0dfc37ccd
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3000f0030c38f0efc3b303
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 463748657
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf1f0c4331f3f3ffc30c4f31
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303833203c83f20f34fcdfc34ccdf337fcd
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0030c38f0efc3b303
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 463908657
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf13cc7f3103c7c31f3f3ffc30c4331
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3f37fcd0ccbccdf037f0d33343cd
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0030c38f0efc3b303
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 525348657
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302f334002c0080f1c3c4c3c00c3c30f0c4ccd
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30cf0efc38003003830efc080c2c30b30e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 526948657
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbccd30cbc32f0c40f100c3c3030f0ccd
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00c0c3f03830efcc8cf2f3c8f0e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1868868657
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c3cf3cf0ffc0c3c0cc333000c3030f0c3f30
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337cf1ffc7c0dfcc40f1f3f3ffcf0c4cf1
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00ff0e000f003f03830e3f37fcd3038f0e
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3c3003cc0f030f0c3cc0cf03fc0c3c3
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 5708868657
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f003300fc033c3bf0e303bc0e0c38003
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcf0c00f303f0c33c0ff03030c3c3
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8268868657
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0dfcc40f130c7c313cc7cf1
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00ff0e000f003f03830e3f37fcd3038f0e
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f3c3003cc0f030f0c3cc0cf03fc0c3c3
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 12108868657
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f003300fc033c3bf0e303bc0e0c38003
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcf0c00f303f0c33c0ff03030c3c3
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15948868657
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c0dfc34ccd03c7cf1f0c4f31fcc7ff1
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc030c38f0eff34c0ef03bf0e
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3c300fcc3f030f0c3cc0cf03fc0c3c3
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 18508868657
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f003300fc033c3bf0e303bc0e0c38003
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fcf0c03f30ff0c33c0ff03030c3c3
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 21068868657
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0dffc4c0df0340f1f3c7c313ff3ffcfcc43f1
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033c3bf0e000cc0ef03bfcdf334fcd003830e
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3c3cf0c03ffc0c0c30c0f3033c0f0c3
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 22348868657
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c4f3310f0f3fff00c0f0f031ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c0c3f3330c3f033030cc3c30fc38ffcd0cc38fccd003c4f0cd3cf343303
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 24908868657
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03030c303cc0cf03c00cc033c3bf0e000fc03
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f0f0f3c300fc0ff
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 716868657
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 780868657
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f13034c3100c3c3030f3c31
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3803303cf30e003b00e0c38f0e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 845028657
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c3030f0c3c31
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f30c3b30ef334c023038f0e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 845188657
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc337031f0c7c3000c0c3030f00f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0ec0ccc0e0c38f020c0b302fc0b30e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 845348657
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b03303cf30e3008c0e0c38f0e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 845508657
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 845828657
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c3103c70f1c0f0c3c00c3c3000f0c31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b03303cf30e3008c0e0c38f0e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 845988657
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003400cd030c400f100034303c000c7f030000c030300ccc0f031
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc330eccc38c033cc00803020333400020c00b300e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 846148657
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38ccdf334c02f0c40f100c3c3030f30f1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf0e303830ecc3bf0e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 846628657
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 846788657
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 846948657
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 847108657
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c3c3030f00f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303ccf0e303830ecc3bf0e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 847428657
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0d03f30fc00c3c3030f3c31
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0e00cf0330c3b30e003b00e3038f0e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 847588657
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf13c3c7f0f1003c4f031fc0c700f13ccf0333ccccf0303c000c3f030fc0f3f33c
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd33337cccd03334f0cdfc3370ccd30334fcf1ff3c43cf1333c7ccf1cf3c7c0cd
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ecc038030efcccb33323ccc8300ef0ccb033230ccb30323f337fccd00cc83332
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003cff30e300cf330ef0c38330e3cc3b00f3
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 2188868657
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c4c3c00c3030f0c3c3c
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc380f3c3cf30e3337ccd0c38f0e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 6028868657
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccc333c3bf0ec0cfc33
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 8588868657
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c703c00c3c3000f0c3c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3ccf0ef33430ecc3bf0e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 11148868657
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038ccdf33400ef0c40f100c3c3030f30f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033cc38f0efc38c33
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 12428868657
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38ccdf33430ef0c40f100c3c3030f30f1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f3003f00f30cfc33fc38033c0cc0f3
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 14988868657
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03cf0f33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 16268868657
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03cf0f33c3830ecc3bf0e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 18828868657
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cff0ecc38f0ef0cfccdc3c4ccdf0c4030f0c0c3c03c430e
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 21388868657
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0d03f30fc00c3c3030f3c31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33c3bf0ec03830ecc38033
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 25228868657
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e03cf30ef33430e3c380f1c3c4c3c00c3c30f0c4ccd
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcc3f03fcff30fcf3f3ffcf0ff
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1038308657
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f03f03fc3ff003c0cf000c3c30fcc3cf0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f1f3f0ffc3cf3f3c33f3ffc
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038fcdff343023337ccdffc7c0dfc343cd
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f300cf0330c38f0efc3b333
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1039748657
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7f3103c7cf13ff3ffcfcf0cfcf3f3c31
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcd0cc80f2f3343cdf037f0d3334fcd
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc3b033f03830e3c3b333
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1039908657
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0ff0ffc0c3c33c3cf000c3c30fcc03f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4ffcfcf0cfcf3f3ffc
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038fcdff343323337ccdffc7c0dfc343cd
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf0330c38f0efc3b333
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1100868657
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c4cfcf3f0c3c00c3c30f0f3c31
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033303bc0ef034ccdf33430e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 2508868657
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xef334fcd30340f1c3c4ccdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfffcf3f33fcc3cfc3cc03303ccf0e0c3b30efc383f3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 5068868657
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d8500003830000739ce0e16c000050e000a01b98980080073b5601520000a04000000328100000000600a928000180000a00012300548003715
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42c03d778c0005775dc3042c000f13c0081ebbadb85b0001eaac0028073ab300015d9ce0c0006ebb383000039d605c05600039bb
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114193283) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1baecf5dd77501ea01cebb3ece739ce001c0018000), (unpackWindows 6 3 5 0x216c0216002002a40028000), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114193283) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 6348868657
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e00cf30ef33430e3c380f1c3c4c3c00c3c30f0c4ccd
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 8908868657
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ff1ffc7c0d03c4cf1fff3c31fcc7cf1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf0efc3b033303bc0ef334fcdff3430e
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fff30f3cfcf0fcf3f3c3cccf3f3ccff3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 12748868657
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3c0cc3333c3bf0e00cf333
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cf0ffc3c3cf303fc0f3fcfff3003c30f
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15308868657
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0eff34c0e33340f1f037ccdfff3cfc3ff0c3c00c3c3033f3c31
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffffcf3f33fcc3fff3cf0f333cf0333c3bf0e03cc3f3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 16588868657
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bccd3f37fcdf0c40f100c3c3030f0ccd
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffff30ffcfff0fcf3f3fc380f3c3ccff3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 19148868657
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ef0cfccd0c38f0ef0c40f100c3c3030f0ccd
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3fcfff3c3cc3f3cfcfc3f
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21708868657
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37c0d03c43f13337ffc0ff0ffc30f0030f0c03f033f3c31
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcff30fcf3f3ffcccf303cf0f3fc3bc0e0c38f0ec0cfcf3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 22988868657
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3c0c400f103fc433fc000c3f0300c0f03ffc
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0cfcccff30ffccc0f33ff34330e0fc38c3f3
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25548868657
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3337ccd0c3bc3100c3c3030f00f1
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffffcc3ff3fff3f303cf0f30fccff3
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 19268657
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3130c7c31f3f0f3cfcf3ffc30f3ff000f3f3000c3c30f3c3c3c
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0ef03bfcd303830ef337f0d3337ff103c7cf1f034fcd
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 215108657
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd09000acc1342c002b30400000032810152000dc540000dcc71584b20002aa216c8000aa800000000600a928000180000a00012300548000281
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30dcc83b342400560ee128000055601a00aba568d0b000383b000a01b9898068006eb32342c0055d94000398e30285a0000143806802ae94a
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895769204581) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1500dc37300018000), (unpackWindows 7 3 5 0x6858d0900d0015200180028000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895769204581) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 599108657
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c7cf1ffc7c31f3f3ffc00c7f31
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023f37fcd0008ccdf037f0d0337ccd
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030cf0e303bc0e0c3bf0e
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 855108657
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d920000c0800041d030234ec003313693b000cc4d49920000c0800000032810156000e054002800058c00000000600ab2800018001560000a040000e0e815
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x34e8003278e93a000c9e3a4ec000120cd3b00039c3000c383a70e7498198a5a324c000120c0698070b3a000a01c1cba7498000b3201a6066296ac930000483
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708379534862) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x701c1c00300018000), (unpackWindows 14 3 5 0x293b1a76a4e869d274980d301573b25264d926324c00180028000), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708379534862) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1239108657
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c7cf1ffc7c31f3f3ffc00c7f31
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023f37fcd0008ccdf037f0d0337ccd
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccf0e303bc0e0c3bf0e
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 87908657
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7ffc3cf3f3cf3f0031
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 151908657
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc7ffc3cf3f3cf3f0031
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cdf037f0dffc400d30340cd
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38c0e0008302003bc0e
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 215908657
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 407908657
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 471908657
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 535908657
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 599908657
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 727908657
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc3bc0e0c0800e303830e
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 791908657
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc4031fcf3cfcfff0c31
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337c0dffc400d3037f0d
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c38f0efc38c0e0008302003bc0e
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1047908657
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0ffc0c3c3cc3f3000c0c30f0c00f0
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd3337ccd3037c0d0fc7ff10037f0d
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c38f0efc38c0e0008302003bc0e
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1111908657
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc3bc0e0c0800e303830e
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1175908657
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f334fcdff340cd3037c0dfc34ccd
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333c3bf0e00cfc0e030800e303830e
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1239908657
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f334fcdff340cd3037c0dfc34ccd
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc3803303cc30e0038c0ef038f0e
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 216708657
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15755c54054800371500003731c54000000328101f2eabab20054800028100015748a0407c82aeac801f2eabaaa000282aeac885f20002aa000000001802a4a0000600002800048c01f20abaaa0002baaeac8
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf57560ecf0b800383b000e37320ec0783aae55601e001baec807802ae55601e00aba5780003aae91e0000eab8e0a178000050e000f5755d94003d5cacc1000f574b304f0b80157650000e638e08002806e626
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033879203009) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabaa0055d5702ae00dc37300018000), (unpackWindows 6 3 5 0xf0b80f00152001c0028000), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033879203009) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 856708657
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xeac2b1140004b157153c6e002b1140000dcc71500012c48a0405480037150000ac55c540000003281000b8962b200548000281000a0562b2000000001802a4a0000600002800048c000b8562b200002b12281
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf2c562ec0038dcc8bb000eac562ec078815895e01e38561558078e2585563c6e000e2ec078806ebb200018962478002806e6268de20001438003ab12c450000e638e0800062ae382000185624780788158556
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018211397) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6258c2b0056258aab15562401b86e64b0a561400280018000), (unpackWindows 6 3 5 0xf1b80f10152001c0028000), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018211397) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 89508657
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c313cc7f31fff00313cf3f3cf3f0c31
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0d0334ccd0034c0df3c4ff1ffc7c0d
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30e3c3bf0e0038c0eff340320ccbc0e
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 153508657
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d3037c0d0c340cd
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 217508657
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 409508657
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7ffc3cf3f3cf3f0031
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 473508657
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4331fcc7ffc3cf3f3cf3f0031
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cdf037f0dffc400d30340cd
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38f0efc38c0e00c8332003bc0e
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 537508657
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 601508657
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff340cd3037c0dfc34ccd
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc380030c0c30e0038c0ef038f0e
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 729508657
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0e0cc800e303830e
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 793508657
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d3037c0d3c340cd
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0e0cc800e303830e
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 857508657
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031fcf3cfcfff3c31
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37f0d0034c0df0340cd
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0e0cc800e303830e
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1049508657
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03f0ffc0c3c3cc3f3000c0c30f0c3cf0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd3337ccd3037c0d0fc7ff10037f0d
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38f0efc38c0e00c8332003bc0e
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c256M : Machine 4 := unpackMachine4 1113508657
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7ffc33f3cfc3ff0031
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337c0dffc400d3037f0d
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38f0efc38c0e00c8332003bc0e
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1177508657
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff340cd3037c0dfc34ccd
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c3bf0e03cfc0e0fc800e303830e
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1241508657
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff340cd3037c0dfc34ccd
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff0e03cc30e0038c0ef038f0e
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 218308657
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748c090640000302c1900000c0adac000030201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e0ec4bd60c000100f16d0000c33362c000e90cd8b000cd520000383a458002807072e01b001c2ce8c830000403
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395708519950) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038380018000), (unpackWindows 12 3 5 0xc5b56d6006c1b16015783210646b06320c00180028000), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395708519950) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 602308657
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 858308657
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x383a458002807072ede120000c0800041d2302de2a000183800000032810156000e054002800058c00000000600ab2800018001560000a052648000302
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36ec00337cedbb000cdf3b6f0000120cdbc0003ac3000c383b72f76d819cb62324c000120edbc000ce5601b601c30e8dbc000ce5601b60672d8b0930000483
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3808964906034) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x701c1c00300018000), (unpackWindows 14 3 5 0x376d80dbb6f06de2dbb1b760157bc25264e126324c00180028000), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3808964906034) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1242308657
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cff0e0c38f0e00ccc0e000800e3f37f0d3337ccdff37c0e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 91108657
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334002
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 155108657
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc7cfcf0f0f3cfcf3ffc
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0df3c7ff1f0340cd
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38c0e0008302003bc0e
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 219108657
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3bf0ef03800e303830e0008fcdff34ccdf037f0df334302
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 411108657
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 475108657
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7ffc3cf3f3cf3f0031
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340cdffc7c0dfc34ccd
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 539108657
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 603108657
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 731108657
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c270tll c270tlr
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc3bc0e0038c0e0c380023f37fcd3337c0dfc340cdf334302
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 795108657
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334002
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1051108657
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c272tll c272tlr
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334002
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1115108657
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380330c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1179108657
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc380330c38c0ef038f0e030bfcd000bccdfc34ccd3f3400e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1243108657
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f33c3bc0e0c3bf0e003bfcd000bccdfc34ccd3f34c0e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 219908657
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748e090740000382c1d00000e0afbc000038201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38e0ec4bde0e000100f17d8000c333e2e000e90cf8b800cdd20000383a458002807072e01f001c2ee8e838000403
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400003487246) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038380018000), (unpackWindows 12 3 5 0xc5f77de007c1f17015783a10746f073a0e001c0028000), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400003487246) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 859908657
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748e092748000382d9d20000e0b79d800038201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f7cb72d9b3bc800ce5601f60672d9b79d819cb66000a01c1cb807d8070cbade6a00018380000e0e9160001cb72c78fbc800ce56
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96035714) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f76e5b3cb79d800ccf201f6ce5b3cb79db396cf2000f6e5b9b8fbcdb96e6e000ece5b9b8fbcb396e6ecef2ce5b9bb3bcdb96e6e
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef3cb7376f3bc819cddb000fcb7376cfbcf2dcddb3ef2000eb0c0038e0edcb3a4e000120f3b38000483cef200036ccfbc819cddb
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821945842930) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821970246502) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x72dc03396e599cb00701c1c00300018000), (unpackWindows 12 3 5 0xde7603ef3bc9f790157b3a5274e7673a4e001c0028000), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96035714) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821945842930) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821970246502) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 92708657
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31fcf3cfcfff3c31
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0df3c4ff1ffc7f0d
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e00c800e303830e
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 156708657
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830eff37ccd3f37f0df03430d3334032
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 220708657
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380c30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 412708657
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334032
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 476708657
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331fcc7ffc3cf3f3cf3f3c31
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccdffc7c0dfc37ccd
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 540708657
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830e00c8fcdff34ccdf037f0df334332
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 604708657
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c3033c3bc0e0c3bf0e003bfcd00cbccdfc34ccd3f34c0e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 732708657
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 796708657
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33c3bf0ef03800e303830eff37ccd3f37f0df034f0d3334032
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 860708657
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1052708657
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c288tll c288tlr
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334032
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1116708657
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334032
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1180708657
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fc380f30c38c0ef038f0e0fcbfcd00cbccdfc34ccd3f3400e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1244708657
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1308868657
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f13c0c4f33cfccf3f031fc0f3c3300c0f00330000c3f03030cc0333c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3cc3bf30e0f03cf0cdfc334fcf1033c43cf1ff3c4330e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2589028657
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c08330e3c33400f103fc403cd3c0c4303c0cff030f0000c3f03000fc00331
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 2589188657
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c400313c0c403310c3c0303c000c03030fc0c030fc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c300e0cc38000f00f3403023c03400cd3c3340f02
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 2589828657
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3fff00c0f3f3f0ff3c033f00ffc3f0f0ffcc030f0ff0c00030fc0c00c30fccc03cf0
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc38ffcd3cf340fcd03c08fccd003c4f0cd03cc4fc3100cc4f3313fcc403cd
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 2589988657
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031030c433f00ffc0303c0fcc030f0000c3f0300ccc03cf0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c030203c08330e0333403cd03cc400f13c3340fcd
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2590148657
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c43c3c3c0c7fff00cfc3f3f00ffc0303c
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c297tll c297tlr
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc380c023ff34000203c08f3cd3f33403cd003c4f33103cc4ff313c3340fcd
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 2590628657
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e00f3400f13c3340fcd3c0c43ff00c0f030f0000c3f0300cfc00331
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2590788657
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c4f0313c3f3f0fc300c730f00c0f3f030000c330300c3c3f03c
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d3033433f13cfc7f3f1003c4f0f100cc4c331f0cc7f0f1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccbff32fccc80f320fccbc3cd0ccc803cd3c337f0cd30f34f332
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0fff03ff00f0303c3c0ffcc38300ffc038330e3cc38f00f
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 2590948657
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd00f3700f1c0cc400f1303c7303c3c0c430f0000c3f0300c0f00331
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3f0c0f3c3380c0f3303f33f20cc38cf3203ccb0f320cfcb330e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 2591428657
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c030f00fcc3ff30fc3c3fc300ccc3f030000c030300f0c3f330
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4fc310f3f000313c0c4303c0f0f03ff00cfc3f3f0fffc030fc
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccd3cc34ff0d0033403f13c034ff313ccc40f31003c4fc0d
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f0f038330e0fc38033203cc80fcd00f34f3cd3ff34300e
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2591748657
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4303c3c0c403310f3c033f0000c3f0300c3c03ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00fc80ff20cc380f323c33403cd03f340cf2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 3869028657
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0003c03023c33400020c03803f13c0c400f10c0f00030fc0c000f00c3f0f00d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 3869188657
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c33403020cc38f031000c3f0300c0f000f1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3869828657
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c3c0c7fff0ff3c3f3f00c0f3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c0f00c080f020cc38fccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3869988657
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c0f3c3340ccd00c08f031030c43330000c3f0300c0f000f1
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3870148657
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e0303c0f020300803020cc38f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3870628657
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e03f34f0cd00f3403323c0c43ff00c0f030f0000c3f0300cfc000f1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 3870788657
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323c33430f1cc3c7f0cd003c4f031fc0c4303c000c3f0303c0f300f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c3c0f3303fcc0fcf03ff30e0303f330ef0cc8330e3cc3b0c0f
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 3870948657
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccb033230ccbf032cc0c8f03200ccbf0cdc03c4f0cd3c0c40030fc0c0303c003c4c032
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff03f3c0f3f03fcc0fc303ccc0f0f03f300ffcc38300fccc3b30f23c038330e3cc380c0f
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 3871428657
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c0c4fc313ccc430fcfffc0303c0f0f03cfc
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34f30d00fc4f00d3f034ff0d
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e030c8033203cc83c0e
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3871588657
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c43cf13c3c7f031003c7f0f1fccf0333c3ccf0303c000c3f030fc0f0f031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3cc3bf30e0f03cc332f0ccbf0cdff3c4f0cd00cc8330e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3871748657
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c0f033c803f203fc800f13c334303c000c3f0303c0c40332
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 5212868657
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3cf3c03f0ffc3330fcc3c3000c30300cc00f0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f13ff3ffcfcf0cfcf3f3c31
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30eff34c0ef038ccdf337c0dcfc7ff1fc34fcd
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f303003f00f300fc03fc38003c00c303
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 5276868657
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c334330e00c0cf031000c3f0300c0f000f1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 5404868657
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1fcc40f1c3c7c0d
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc03cc38f0e303bc0e0c3bf0e
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f0c3c0cf003f00fcc0c0c30f0cc0f
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 5532868657
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c3c0c7fff0ff3c3f3f00c0f3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0c0f0cc383f0e00c0cfccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 5724868657
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0ef334fcdff37c0e
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c303c00cc03f00f303
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 5916868657
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1fcc40f130c7c313cc70f1
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30e3f37fcdfc34ccdf334c0e
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0cc33300cf03330cf333
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 6044868657
noncomputable def c320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc38033cc3bc0e0c38f0eff37ccd3f37f0dffc7c0d3334c0e
noncomputable def c320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c320tll c320tlr
noncomputable def c320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fcfff30fcccf3f3cf3f303ccf33fccc33330cfc33cccf0f3
noncomputable def c320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cf0ffc3c30f303fc0fcc3f0cf
noncomputable def c320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c320trl c320trr
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tll_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tll.values = true := by
  decide +kernel
theorem c320tlr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tlr.values = true := by
  decide +kernel
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c320tll c320tlr (by decide +kernel) c320tll_closed c320tlr_closed
theorem c320trl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trl.values = true := by
  decide +kernel
theorem c320trr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trr.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c320trl c320trr (by decide +kernel) c320trl_closed c320trr_closed
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 6172868657
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c0c4fc313ccc430fcfffc0303c0f0f03cfc
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34f30d00fc4f00d3f034ff0d
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00ccc0f330003c00330f038330e0fc380c33
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 6236868657
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc4cf1f3c7f31f3f3ffcf0c40f1
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038fcdfc34ccdf337fcd
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c333fc38033c0cf333
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 6364868657
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c3bc0eff34c0e0c38ccdf337c0df3c7ff1fc34fcd
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f303cc333ccccc3300cf033f0cf0f3
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f30f033fc0fc03cc0f0c3f0cf
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 7708868657
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cf3cd3ff34330e003c4f0cd3f0c4f3313fcc4fccd
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8989028657
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3ff30003c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310f3f000313c0c43c3cfcfc3fff00c0f030fc
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cc34ff0d00334f00d3fcc400f100fc4fc0d
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e3cf34ffcd00c083c0e
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 8989188657
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc538a0405480002810000000ca040698d8a4e4000b162b2e000ac58acb801a716293900028d8acb89a6e38c62c269bc6318b09a6e000e2c000000001802a4a0000600002800048c9a6e01c62c000a8d8acb8
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd1629d3c069c62c52600003629c5c002806c52634d318c59740002b2c30201a638b1498d34807165d000cc5666c4000315965534d238b2ea400031596150000c53aa64d34806cba934d318b2ea4d348e3165d
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682809877) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc5663188e3100e318b0716006c8b1436280018000), (unpackWindows 6 3 5 0x699a69015200180028000), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682809877) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 8989828657
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cfcfc3f0f0ff3c3fff0fccc03c30ff0c3f030000c03030030c3ff30
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c0f00c08f3cd3ff34330e3c33400f100334f3313c0c4fc313fcc4fccd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c328M : Machine 4 := unpackMachine4 8989988657
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0cc383f0e3ff34fccd3cf3403023c33400f100334f331030c4fc313fcc40ccd
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 8990148657
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0310f0f00031fffc3fcf0fcfc0303cffcc3fc30fccc3f030000c030300f0c3f0f0
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c0f00c08000203008330e3cf34f0cd3f33400f13ccc4ff3100334ffcd
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 8990628657
noncomputable def c330tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c330tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c330tll c330tlr
noncomputable def c330trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33400cd3c334ff313c0c4fc313ccc400f1
noncomputable def c330trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc3803323cf340fcd3ff340f32
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c330t⟩
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  decide +kernel
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 8991428657
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310f3f000313c0c43c3cfcfc3fff00c0f030fc
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cc34ff0d00334f00d3fcc400f100fc4fc0d
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e3cf34ffcd00cc83c0e
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 8991748657
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0310f0f00031fffc3fcf0fcfc0303cffcc3fc30fccc3f030000c030300f0c3f0f0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f0cc383f0e00fc80332033c80ff23cf34f0cd3f33400f13ccc4ff3100334ffcd
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10269028657
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c0f3ff3400020cc38f0cd3f334ff313f0c4f331003c4f3cd
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 10269188657
noncomputable def c334tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229bb2acaa804aecab2aa229b806caa804ae01b2aa006bb2acaa8000a0001232298800048c00000000600a9280001808a4a000060006b806caa8
noncomputable def c334tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x128b2ac4d48a62eab1352298806c4d404a201b1352298b2ac4d404aec53aaa229bb94eaa88a6eeab2aa012bbaacaa88a6ec53aaa012bb94eaa8
noncomputable def c334tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28918336168) c334tlll c334tllr
noncomputable def c334tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x251480036154c52000e2c400000032810152000d855314800361504a2e53935005480002818a62c539350128b14e4d48a62e5393513148000281
noncomputable def c334tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30d8abb94c52362aee5314a9d58b19452a7562c400929d58b14c5356562c6514d5958b14c5236562c65148d958b1002436562c400955958b1
noncomputable def c334tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548123580593) c334tlrl c334tlrr
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79652635860) c334tll c334tlr
noncomputable def c334trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13148d9565d94523655976514a9cabb90024a72aee40030d9565d9453562aee4009558abb90024362aee4003558abb94c53562aee5314a9cabb9
noncomputable def c334trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2806c5268a6201b149800929d565d0000c538c0800032ac91a00255655975314a9d565d000d5655975314d59565d94535655976514a9d565d
noncomputable def c334trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430162525) c334trll c334trlr
noncomputable def c334trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aac94a0000c53a52a298b94e52604a2e53949800032ac94a04a2eab149a298b14e5268a62cab1498128b2ac5268a62eab1498128b14e526
noncomputable def c334trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24a729d1c009558a7474c52a729d1e514a9ca74700243629d1d314d58a74700003629c5d3148d8a74794523629d1e514d58a747
noncomputable def c334trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60090698) c334trrl c334trrr
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79591556390) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548137765817) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x29d5ab2a3655ca7314e7558cab003629caab1436280018000), (unpackWindows 9 3 5 0x1204a314c6514a629015200180028000), c334t⟩
theorem c334tlll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlll.values = true := by
  decide +kernel
theorem c334tllr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tllr.values = true := by
  decide +kernel
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28918336168) c334tlll c334tllr (by decide +kernel) c334tlll_closed c334tllr_closed
theorem c334tlrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrl.values = true := by
  decide +kernel
theorem c334tlrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrr.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548123580593) c334tlrl c334tlrr (by decide +kernel) c334tlrl_closed c334tlrr_closed
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79652635860) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trll.values = true := by
  decide +kernel
theorem c334trlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trlr.values = true := by
  decide +kernel
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430162525) c334trll c334trlr (by decide +kernel) c334trll_closed c334trlr_closed
theorem c334trrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrl.values = true := by
  decide +kernel
theorem c334trrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrr.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60090698) c334trrl c334trrr (by decide +kernel) c334trrl_closed c334trrr_closed
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79591556390) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548137765817) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 10269828657
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd00008330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 10269988657
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc3800023cf34ffcd00c080ccd00334f0cd3fcc40c313f0c4f331003c4fccd
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 10270148657
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd00008330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 10270628657
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34f0cd3f33400f13f0c4f3313fcc400cd
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc38033203f34ffcd000c80f32
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 10271428657
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c000f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334ff0d3c334fc0d003c403f13c034f30d
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c3f0e0003c3c0e3ff3400320c038330e
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 10271588657
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd000c8330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 10271748657
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e0303c0ff2003c803f20cc38f3cd3ff34f0cd3fcc400f13f3340032
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 11612868657
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3103c7ffcfcf3cfcf0c7c3cffc0c3cfcc0030f0c0330f3c0f3c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 11804868657
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38c0ef334fcdff37c0e
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033cc0f030c3c3003fc0f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 11932868657
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 12124868657
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380033038fcdff34ccdf037f0df337c0e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 12316868657
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303ff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 12444868657
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc330c38f0eff34c0ef03bf0e
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 12572868657
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0d0fc7ff1f034ccd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ff0ef03830e3c38033
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 12636868657
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c380333038fcdff34ccdf037f0df337c0e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 12764868657
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c0f3fc380330fcc30e303bc0e3f37f0d3337ccdff34f0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 14109028657
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c430fc0f3f0f031fffc0303c033c3fcf0fcfc03c3c
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ff0d00334f0cd3c034fc0d3fcc400f100fc4f30d
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc383f0e000fc300e3cf34ffcd00c083c0e
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14109188657
noncomputable def c352tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x127806caa8001e01b2aa0067806caa88a5e01b2aa0002800048c00000000600a9280001808a4a0000602298800048c
noncomputable def c352tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b2b64d401a201b1352298806c4d404a201b1352297dab6aa88a5ecadaaa0127b2b6aa8019f6adaaa0127dab6aa8
noncomputable def c352tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27836246696) c352tlll c352tllr
noncomputable def c352tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251480036150152000d854d1480036154c52000d85531480002818a636ad9350128dab64d401520000a040000003281
noncomputable def c352tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x243656cf53148d95b3d94523656cf40030d95b3d4c52000e2c651480038b100003656cf4d148d95b3d
noncomputable def c352tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898856138929) c352tlrl c352tlrr
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79644288212) c352tll c352tlr
noncomputable def c352trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1314d6d58d94c5236563665148d958d90024365636400956d5b3d34535b56cf5314d6d5b3d94535b56cf40030d958d9
noncomputable def c352trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a201b1498068806c5268a6201b14980005ab691a00255b5636400032b63020000cada468002806c526
noncomputable def c352trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548214618329) c352trll c352trlr
noncomputable def c352trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30d8a7c70000cada5280005ab694a00003629e5e298dab65268a62cad9498128b2b652601a36ad9498128dab6526
noncomputable def c352trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x255b29f1d314d6ca7c794535b29f1c00356ca7c74c523629f1e5148d8a7c700243629f1cd14d6ca7c7
noncomputable def c352trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898870323143) c352trrl c352trrr
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28104680742) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896359229) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 11 3 5 0x48128c53101a328a53149a29015200180028000), c352t⟩
theorem c352tlll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlll.values = true := by
  decide +kernel
theorem c352tllr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tllr.values = true := by
  decide +kernel
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27836246696) c352tlll c352tllr (by decide +kernel) c352tlll_closed c352tllr_closed
theorem c352tlrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrl.values = true := by
  decide +kernel
theorem c352tlrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlrr.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898856138929) c352tlrl c352tlrr (by decide +kernel) c352tlrl_closed c352tlrr_closed
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79644288212) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trll.values = true := by
  decide +kernel
theorem c352trlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trlr.values = true := by
  decide +kernel
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548214618329) c352trll c352trlr (by decide +kernel) c352trll_closed c352trlr_closed
theorem c352trrl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrl.values = true := by
  decide +kernel
theorem c352trrr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trrr.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898870323143) c352trrl c352trrr (by decide +kernel) c352trrl_closed c352trrr_closed
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28104680742) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896359229) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 14109828657
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc03023cf34ffcd0cc38f0cd03334ff313f0c4f331003c4fccd
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14109988657
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c3f3c3340ccd00c08f031030c43330000c3f0300c0f000f1
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 14110148657
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0f031fffc3fcf0fcfc0303cffcc3f3300fcc3fc30000c3f0300ccc3f0f0
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c3f00c08000203008330e3cf340ccd3f33400f13ccc4ff313c334ffcd
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 14110628657
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0310cfc03ff00c0f030f0000c3f0300ccc03cf0
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0f320cc380fcd3c3340ccd00f340332
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 14111428657
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310c3f03cfc3c0c4303cff3c3f3f0fffc03c3c
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ff0d00334f0cd3c034fc0d3fcc400f100fc4f30d
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc383f0e000fc300e3cf34ffcd00cc83c0e
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 14111588657
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cdf6adaaa0007dab6aa88a5f6adaaa2297b2b6aa82cde01b2aa0007b2b6aa82cdecadaaa0007806caa8000acada670002dab699c000a000123000000001802a4a000060229280001808a620001232297806caa8
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd95b3d4c52000e2c671480038b14c52000d85400056c72810152000d85671480036154c520000a04b38dab64d401520000a04b38b2b64d42ce201b1352298b2b64d48a636ad93500000003281
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399059668) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2806c5260000cad8e080005ab63829c535b563640598d958d94c535b56364059d6d58d94c523656366714d6d5b3d01675b56cf400056d5b3d9c523656cf40598d95b3d4c535b56cf67148d958d9
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x59d6ca7c74c535b29f1e714d6ca7c79c523629f1c00056ca7974c523629f1c0598d8a7c7000b6ad9538b38dab6526000acad9538b38b2b65262ce201b149a298b2b65268a636ad94980000d8a797
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399059750) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311187229501) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 8 3 5 0x16659c6298ce294c5202a40028000), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399059668) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399059750) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311187229501) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 14111748657
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc380c3f00fc80332033c80ff23c334f031003c43330000c3f0300c0f00ccd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15452868657
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31fcf3cfcfff3c31
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c360tll c360tlr
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15644868657
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e3f37fcdfc34ccdf33400e
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f0cfc0ff0f0c03f000c303030cc3f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 15772868657
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15964868657
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e000cc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 16156868657
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16284868657
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0dfcc40f130c7c313cc7cf1
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff0e00ccc33f03830e3f37fcd3038f0e
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc03ffccfcf3ffccc3f
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 16412868657
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7ffc33f3cfc3ff0c31
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37c0df3c43f1ffc7f0d
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fff0ef03830e3c38033
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16476868657
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fff0e0c38f0e00ccc0e3f37fcd3337ff1f037f0df337c0e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16604868657
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31f3f3ffc30c4f31
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bfcd303bccdf037f0d3334fcd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0f33c3bf0e00cc3f3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16669028657
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc0c0f3f03c3c3f0c0f0000c3c030fc0c3c0f0
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc034f3f1fcfc7f0f1fc0c400f13c3c433f1
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330efcc08f00efc0383302fc334f002fc008f302
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0fc3c3f3f0fff03ffcc38303f3c0fc0c3f
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16669188657
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0cc383302ccc0b330e303c4f031003c4303c000c3f030cc0f0f0cd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 16669988657
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300ccc3f3300fcc03c30000c03030fc0c3fc30
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c400313c0c4303cff3c3f3f0fffc03c3c
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334f0cd033340c0d3ccc4ff31003c400cd
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc330e0fc3833023ff34000200c083f02
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16670308657
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3c33433020cc38f031000c3f0300c0f000f1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 16670788657
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f13c3c7f0f1fc0f0f031000c3f0300c0f3f031
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0cc38f30e0ccc8f332fcccbf30e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16670948657
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fcccbf0cdfc0c833323c0c400f1000c3f0300c0f0f0cd
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff03f030fc3c3f3cc3bf30efc3cbf00e0cc38f03f
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 16671588657
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ce36ada75005480002818ce2cada752338806c9d42ce2cada750b38dab69d4000b6ada672338800048c000acada672292800018000000000600a928000180000a0001230b38806c9d4
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598d958d99c663656364059d6d5b3d9c663656cf400056d5b3d9c675b56cf671980038b100003656cf405480036150000000ca0400056c72819c52000d8540598d95b3d
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685562520193) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2337b2b6aaa001f6adaaa8007b2b6aaa2cde01b2aaa337806caaa2cdecadaaa8b38806c5268ce201b14980005ab63829c675b5636400032b6382000a01b1498007806caaa
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59d6ca7c79c675b29f1c0598d8a7c700003629e5c00056ca7979c663629f1c002dab654e2ce36ad9538b38b2b654e8cdf6adaaa8002b2b654e8ce2cad953a338dab654e
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770907531946) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24116025561) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16ad995b56d51b2a01b00018000), (unpackWindows 8 3 5 0x9c6602ce33896719c5202a40028000), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685562520193) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770907531946) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24116025561) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 16671908657
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc33320cc380c3f3c0c400f1000c3f0300c0f0f0cd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 18012868657
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc30f0f3c33f00cc333000c3030f0c3f30
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7f3103c4cf1f3f3ffcf0f0f3cfcf3c31
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bfcd303bc0e3337ccdffc7c0dfc34fcd
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffc0c03f30ffc03fc38003300cf03
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 18076868657
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f0cc0c330eccc3b3303303c4f031003c4303c000c3f030cc0f0f0cd
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 18204868657
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc38003cc3bc0e0c38f0eff37ccd3f37f0dffc7c0d3334c0e
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0ffc30f0ccc3f30f3c3030cf03fc0c303300fc03cc0f0c3
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcf3ffcfc33f30ffc3fccff0ff
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 18332868657
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7c31f3f3ffc30c4f31
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c38fcdfc34ccdf337fcd
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 18524868657
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3bfcd3337ccd3f34c0e
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 18716868657
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c4f31fff0c31f0c7f31
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c38fcdfc34ccdf337fcd
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf3300ccc33f0cff33
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c383M : Machine 4 := unpackMachine4 18844868657
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc3803330cc30eff34c0ef038f0e
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc03ffccfcf3ffccc3f
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 18972868657
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bfcd0038c0e3337ccdf034f0dfc34fcd
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3300fcc3f30cfc333c3bf0e00ccf33
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 19164868657
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd3038ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccf33fccc0f300ccc330c38f0efc3bc33
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3cfff3f00fcc3ff0fc0ff
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 20508868657
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c000f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c386tll c386tlr
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f0e000fc3c0e3ff34300e0cc38fccd3fc34f0cd3f03400f100fc4f00d3cc34f3cd
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 21788868657
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcf3cd3ff34330e003c4f0cd3f0c4f3313fcc4fccd
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23069188657
noncomputable def c388tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x128b2acaa88a6201b2aa0128806caa88a62cab2aa0002800048c00000000600a9280001808a4a0000602298800048c
noncomputable def c388tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a63653eaa2298bd4faa804a2f53eaa2298b14faa804a2fab2aa2298daacaa804a36ab2aa0128b14faa8
noncomputable def c388tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377464335016) c388tllll c388tlllr
noncomputable def c388tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b2ac4d404a3655aaa2298806c4d404a201b1350128bd56aa88a62c55aaa0128b156aa88a62f55aaa2298d956aa8
noncomputable def c388tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a2f53d350128b14f4d48a62f53d350128daac4d48a62fab1350128beac4d48a636ab1352298b14f4d4
noncomputable def c388tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79644247252) c388tllrl c388tllrr
noncomputable def c388tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79684762280) c388tlll c388tllr
noncomputable def c388tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131480002818a636559350128d9564d401520000a06298bd564d404a3653d352298b1564d404a2c559350128bd564d4
noncomputable def c388tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2436562c53148d958b1945236562c531480038b10152000d85531480036159452000d85651480038b1
noncomputable def c388tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c388tlrll c388tlrlr
noncomputable def c388tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24ab562c5314aad58b19452ab562c6514a9f58b1945356562c400955958b14c52a7d62c400929f58b1
noncomputable def c388tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c52a7aacf6514d58ab3d0025562acf4003558ab3d4c52362acf65148d8ab3d0024362acf5314d58ab3d
noncomputable def c388tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 819505981) c388tlrrl c388tlrrr
noncomputable def c388tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311262726321) c388tlrl c388tlrr
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377492264148) c388tll c388tlr
noncomputable def c388trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2514d595645945236559140090d956454c5356559140092acab3d0024a7aacf5314aacab3d9452ab2acf53148d95645
noncomputable def c388trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9452362a3640092ad56454c52362a365314aad56454c52a7d5916514a9f56450024a7d5916514aad5645
noncomputable def c388trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505659973) c388trlll c388trllr
noncomputable def c388trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9452ab2a36400929ea8d94c52ab2a365314a9ea8d94c53562a366514d58a8d90025562a366514a9ea8d9
noncomputable def c388trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a62fab149a298b2ac52604a2cab149a298806c5260000c53cc08000315691a000a01b1498128806c526
noncomputable def c388trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2460788953) c388trlrl c388trlrr
noncomputable def c388trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430118105) c388trll c388trlr
noncomputable def c388trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2298b15652604a2f53d49a298d94f52604a3653d498128b14f5268a636ab1498128daac5268a62c53d49a298bd4f526
noncomputable def c388trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc53e5280003eac94a00016ab2528128d9565268a62f559498128bd565268a63655949800032ac94a
noncomputable def c388trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79642846502) c388trrll c388trrlr
noncomputable def c388trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x243629f1d3148d8a7c794523629f1c000595694a0001653e528000315694a0000f55a5280000d8a797
noncomputable def c388trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24ab29f1d314aaca7c79452ab29f1e514a9ea7c794535629f1c009558a7c74c52a7a9f1c00929ea7c7
noncomputable def c388trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311262681031) c388trrrl c388trrrr
noncomputable def c388trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64289098) c388trrl c388trrr
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79656830246) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548167519037) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb2acf5598ab2ad553eb56546cad94f7a9ec53ed563eac655801b156529eaab1436280018000), (unpackWindows 8 3 5 0x240946298ca294c5202a40028000), c388t⟩
theorem c388tllll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllll.values = true := by
  decide +kernel
theorem c388tlllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlllr.values = true := by
  decide +kernel
theorem c388tlll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377464335016) c388tllll c388tlllr (by decide +kernel) c388tllll_closed c388tlllr_closed
theorem c388tllrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllrl.values = true := by
  decide +kernel
theorem c388tllrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllrr.values = true := by
  decide +kernel
theorem c388tllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79644247252) c388tllrl c388tllrr (by decide +kernel) c388tllrl_closed c388tllrr_closed
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79684762280) c388tlll c388tllr (by decide +kernel) c388tlll_closed c388tllr_closed
theorem c388tlrll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrll.values = true := by
  decide +kernel
theorem c388tlrlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrlr.values = true := by
  decide +kernel
theorem c388tlrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c388tlrll c388tlrlr (by decide +kernel) c388tlrll_closed c388tlrlr_closed
theorem c388tlrrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrrl.values = true := by
  decide +kernel
theorem c388tlrrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrrr.values = true := by
  decide +kernel
theorem c388tlrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 819505981) c388tlrrl c388tlrrr (by decide +kernel) c388tlrrl_closed c388tlrrr_closed
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311262726321) c388tlrl c388tlrr (by decide +kernel) c388tlrl_closed c388tlrr_closed
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377492264148) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trlll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlll.values = true := by
  decide +kernel
theorem c388trllr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trllr.values = true := by
  decide +kernel
theorem c388trll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505659973) c388trlll c388trllr (by decide +kernel) c388trlll_closed c388trllr_closed
theorem c388trlrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlrl.values = true := by
  decide +kernel
theorem c388trlrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlrr.values = true := by
  decide +kernel
theorem c388trlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2460788953) c388trlrl c388trlrr (by decide +kernel) c388trlrl_closed c388trlrr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430118105) c388trll c388trlr (by decide +kernel) c388trll_closed c388trlr_closed
theorem c388trrll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrll.values = true := by
  decide +kernel
theorem c388trrlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrlr.values = true := by
  decide +kernel
theorem c388trrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79642846502) c388trrll c388trrlr (by decide +kernel) c388trrll_closed c388trrlr_closed
theorem c388trrrl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrrl.values = true := by
  decide +kernel
theorem c388trrrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrrr.values = true := by
  decide +kernel
theorem c388trrr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311262681031) c388trrrl c388trrrr (by decide +kernel) c388trrrl_closed c388trrrr_closed
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64289098) c388trrl c388trrr (by decide +kernel) c388trrl_closed c388trrr_closed
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79656830246) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548167519037) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23069508657
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f00308330e0fc38fccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 23069828657
noncomputable def c390tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9dea01c62c277a80038b0adea000e2c0002800048c00000000600a9280001800000a798600002a9e648c
noncomputable def c390tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a67162aef277a8d8abbcadea362aef2b7ac6318b09dea38c62c2b7a8e318b09deb18c62c0a998d8abbc
noncomputable def c390tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821308080) c390tlll c390tllr
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd6f18b2aa6f5b8e2caa94cef18b2aa6f5b806caa90152f53e66533b806caa94cee38b2aa405480036150000000ca040003cc3281adeaa7aaef2b7ac58abbc2a66a7aaef277aa9eabbc01520000a04054b14f999
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713015856060) c390tll c390tlr
noncomputable def c390trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cef18c595533b8e31655bd6e38c595533b8071655bd6ec53eaa533bbd4faa9bd6ef53eaa6f5b8071655
noncomputable def c390trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadea38b1578a998e2c55e9dea38b1578002b14f5260000c53cc080003d4f302000a01b1498002bd4f526
noncomputable def c390trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254450853461) c390trll c390trlr
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd6ea7a9f5ef5bc58a7d74ceea7a9f5c054a9ea7cf0000a7a9e5c054c58a7cf4cef1629f5eb7abd4f55e2a66f53d57a77abd4f55e9deac53d57a77ac62c55eadeb18b1578a99b14f55eadeac53d5780000d8a797
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728473191774) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321693674153) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x23188e3100e2f53d8a7c62c1c5801b14f5458a1b14a7980018000), (unpackWindows 8 3 5 0xbd6e99deb7acef52a6602a40028000), c390t⟩
theorem c390tlll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlll.values = true := by
  decide +kernel
theorem c390tllr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tllr.values = true := by
  decide +kernel
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821308080) c390tlll c390tllr (by decide +kernel) c390tlll_closed c390tllr_closed
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713015856060) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trll.values = true := by
  decide +kernel
theorem c390trlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trlr.values = true := by
  decide +kernel
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254450853461) c390trll c390trlr (by decide +kernel) c390trll_closed c390trlr_closed
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728473191774) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321693674153) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23069988657
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03f30ffcc03330000c3f030ff0c3f330
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c43c3c3c0c7fff00f3c3fcf0fcfc0303c
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c391tll c391tlr
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc330e0fc380f023ff3403020030803cd03334fccd003c403313ccc4ff313c334f3cd
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23070148657
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc00c20300803020cc38f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 23070628657
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcffcd003c8330e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 23070948657
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc330e0c0383c0e0fc38f3cd3ff34f0cd3fcc400f13f33400f2
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 23071428657
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff03ffc0c0f3f3f0fffc03c3cff3c3ff30fc3c3fc30000c3f030fccc003f0
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e030fc00f23cf34ffcd0cc380ff13c334ff313f0c4f331003c4fccd
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23071588657
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc4fc313ccc43cfc0c0f03c3c0c3f0f031
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c396tll c396tlr
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f0e000fc3c0e003c8300e0cc38f3cd3c334fccd3cc3403f13c034fc0d3fc34ffcd
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23071748657
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c3f00fc80ff20cc38f3cd3ff34f0cd3fcc400f13f33400f2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 24412868657
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3c30f3c3c0cf3cf0ffc033000c3c30fcc003c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c7c313cc7ffcf3f03fc30c7f31
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38f0e0038c0ef03bccd3f37f0df034f0d3337fcd
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3000c0c300fc0ff
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 24604868657
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30c38f0eff34c0ef03bf0e
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30ffc3f0cfccff
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 24732868657
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3bf0e000fc0e3f37fcd303830e
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 24924868657
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc380030c0c30eff34c0ef038f0e
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 25052868657
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0f031fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3030fcffcd0cc383f0e3c334fccd3ccc4ff31003c4f3cd
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 25116868657
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d03c7cf1f0c4f31fcc7ff1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0e0038c0ef334fcdff37c0e
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 25180868657
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc3f0e0f038330e003ccf3cd3ff34f0cd3fcc400f13f334300e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 25244868657
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd3038ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fccf33fccc0f300ccc330c38f0efc3bc33
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f00fcc3ff0fc0ff
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 25372868657
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30e3c3bf0eff34c0e3337ccd3f37c0e
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 25436868657
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0efc38033303bc0ef334fcdff3430e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 25564868657
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c3bf0e00cfc0e3f37fcd303830e
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 227908657
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf0340cdf0c4cfc3ff00f1ffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8f3efcf83fef0f803e30fbfcd0f34fcd0c0833e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 611908657
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08fcdff37ccdf037f0d33343cd
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030ff3ef0f833e3cf8003
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 867908657
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdf0c7cfcfff00f130f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff8c3ef0fbfcd0f34fcd0c0833e
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1251908657
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c3cf0c40f1f3c0ff000c3c3033c3ff0
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cfbf3e03cc3020f34fcdff3433e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 100708657
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c7f3cf0f0f3cf3f3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 164708657
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c7cfcf0f0f3cfcf3ffc
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf337c0d03c7cf1ffc7f0d
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3eff3430230f833e
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 228708657
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cfbfcd0f34fcd3337ff1f037f0df334002
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 420708657
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 484708657
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c7cfcf0f0f3cfcf3ffc
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337f0df3c7ff1f0340cd
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3eff3430230f833e
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 548708657
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cfbfcd0f34fcd3337ff1f037f0df334002
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 612708657
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 740708657
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7f3c30f3c3c3cf3cfc
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337f0df3c7ff1f0340cd
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3eff3430230f833e
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 804708657
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7ffc3cf3f3cf3f0c31
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c421tll c421tlr
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf3efcfbc3e0c08c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1060708657
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3eff3430230f833e
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1124708657
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3ef0f830230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1188708657
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c424tll c424tlr
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff3e00cc33e30fbc3e3cf83023f37fcdf337c0dfc34ccd0f340c2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1252708657
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c425tll c425tlr
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303ccf3ef0f833efcf83023f37fcdf337c0dfc34ccd0f34c3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 229508657
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0c40f1c3c40cd
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efccb03e30fb3323f37fcd0cc8f32
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f0feccf8f3efcfb3fe
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 869508657
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdf0c7cfcfff00f130f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8c3ef0fbfcd0f34fcd0cc833e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 102308657
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c3fc3ff000f0cf000c3c30fcc3cf0
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc7cfc0cf0f3cfcf3ffc
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdfc34ccdf337ff133c7cf13fc7c0d
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3eff3433230f833e
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 166308657
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37f0d0037c0d0c34ccd
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e00c833230f833e
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 230308657
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7cfcf0f0f3cfcf3ffc
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f340cdffc7c0dfc34ccd
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e0cc803e30f833e
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 422308657
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c7f3cf0f0f3cf3f3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 486308657
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7c310cc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cf8fcdf3343cdfc37cf1ffc7c0d3337fcd
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 550308657
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 614308657
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c434tll c434tlr
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf3ef0f833efcf83323f37fcdf337c0dfc34ccd0f34c3e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 742308657
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 806308657
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7cfcf0f0f3cfcf3ffc
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0d3037c0d3c340cd
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e0cc803e30f833e
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 870308657
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f833230f833e3f37ccd0f37f0dffc7c0d3337fcd
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1062308657
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3eff3433230f833e
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1126308657
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0df3c43f1ffc7f0d
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3eff3433230f833e
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1190308657
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c440tll c440tlr
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff3e03cc33e30fbc3e3cf83323f37fcdf337c0dfc34ccd0f343f2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c441M : Machine 4 := unpackMachine4 1254308657
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff3e03cc33e30fbc3e3cfbfcd0f34fcd3337ff1f037f0df334332
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 38468657
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbccdf3c4ccd0cfbc3103c4c3c00c3c30f0f0cf1
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1322308657
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3cfbf3e0cf8cc2f30b33e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 9002308657
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfb00f0cf8cc2f308f3e3337c3103c4c3c00c3c3030c7ccd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 15402308657
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf3efcf833e330bcc2ccf8ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 21802308657
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf3efcfbcc2f334cc20cfbcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 23082308657
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ec0fc33e330bcc23cf80f13334c3c00c3c30f0c7ccd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1323108657
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c4cfc30f3c3c03c0030c0c3c30c3c3cfc
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303cf3efcfbc0ff0fbcc230fbc023337ccd330833e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 2603108657
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3ff3e0cfb33e3cf830f
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 7723108657
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff08cc2f308fc2ff37c023337ccd3f37f02
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ff3ef0f833e3cf8c0f
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 15403108657
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcf3e330bcc20cfbf3e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 16683108657
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3cfbcc20cfbf3ef3340f13334c3c00c3c30f0c4cc2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 20523108657
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c343f1ffc4c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2fc08cc2f308c02f008fcd3337ccdff34f02
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3cfbf3e30fbc3e0cf803f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23083108657
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcf0c20ccf80cfe3c0c400f1000c3f0300c0f0f0cd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1323908657
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c3c00c3030f0c3c3c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cf3efcfbcf23337ccd33c833e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 7723908657
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc0f0cf8cf2f3c8f3e3337c3103c4c3c00c3c30f0f3ccd
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14123908657
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0fc33e33cbcf23cf80f13334c3c00c3c30f0c7ccd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 15403908657
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0fc33e33cbcf23cf80f13334c3c00c3c30f0c7ccd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 21803908657
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0fc33e33cbcf23cf80f13334c3c00c3c30f0c7ccd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1324708657
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334c3230340f1c3c4ccd30c40fcc3f003c00c3c3030f3c31
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f33e3cfb03ef3c803e0cfbf3e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 3884708657
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03e33c8c32f0cbcf233340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c0fec3f8f3e0cfb33efcfb0cf
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 7724708657
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf13fc7ff1fcc40f1f3f3ffcf0c4cf1
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2ff37c323337ccd3f37f32
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff3ef0f833e3cf8ccf
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 14124708657
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3203c7c0d3334cfcf3f0c3c00c3c30f0f3c31
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cf8f3ef3c8c3ef0fbf3e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 15404708657
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3cfbcf20cfbf3ef3340f13334c3c00c3c30f0c4cf2
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 16684708657
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf2f0c40f100c3c3030f0ccd
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33fbcfe0cf8f3efcf8cff
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 20524708657
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccd0fc7c3103c7c0d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcf3efcfbcfff0fbff230fbcf2f0c8cf23fc833e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 23084708657
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbf33efc0f8f0f2fc3c8333efc33400f13c334303c000c3f0303c0c7f032
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffff0ffffff8f0ff0cffc0ffe0fff8f3fefc3f833fefcff8fffe
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 108868657
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330f33ef33433e3cfb0f1f0c40f130f0030f0c303c30c4ccd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 173348657
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d3337c3100c3c3030f00f1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330c33ec008c02f00b33e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 174948657
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fcf8cc30cf8c32f0c8f3e33340f1c034c3c00c3c30f0c7ccd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 237028657
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 237188657
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc334031f0c7c3000c0c3030f00f1
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3e300f03e0cf8f020c0b302fc0b33e
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 237348657
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 237508657
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3000cc03330cf3ec0f833eccfbf3e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 237988657
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 238148657
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008ccdf337002f0c40f100c3c3030f30f1
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc030cfb33ec0f8c3ef0f8f3e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 238308657
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4ccdf337c3100c3c3030f00f1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330ff3e0cfb33e3cf8c03
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 238788657
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 238948657
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4ccdf337c3100c3c3030f00f1
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33ef0cb03e0cf8f3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 239108657
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 239588657
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1f0f3c3100c3c3030f00f1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33ec0cb03e0cf8f3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 239908657
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030f00f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1580868657
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f330fcc33cf833eccfbf3e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 5420868657
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30ff3eccf8f3e000fccdc3c4ccdf0c4030f0c0c3c03c433e
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 9260868657
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00ffcf833e3cf8cc33337c3103c4c3c00c3c3030c7ccd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 11820868657
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff00ccc3f30f0033cfbf3e000cc03
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 15660868657
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30cf3e0cfb33efcf8ccd03c70f130c4030f0c0c3cf0c7ccd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 18220868657
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f0033cfbf3e000cc03
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 22060868657
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30cf3ef33433efcfbcf103c4cf1f0f0030f0c0c3cf0c4ccd
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 24620868657
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0fff3e0cf8f3e330c0f13334c3c00c3c30f0c7ccd
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 428868657
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330c33ef3c4ccdf334f3e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 493348657
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29c30000302c5380000c08c630000302000a01db4f40000ed6d4de18c0000c0800000032810156000e054002800058c00000000600ab2800018001560000a069ce0008d35
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x578003b43002601dadaf14e011ac72000c3b5a9a8d4e011ac72e71a000100cd4e0003e5a01a801db96b98a0000e22a7380001a380000eda996000a01c1eba9cc0008a6a
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95265538) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed600ec00200018000), (unpackWindows 13 3 5 0x539cc5386a729cc731401a802ae9c370c6318c00180028000), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95265538) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 494308657
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c37ff10034c0dfcc40f1fff0031f0c7cf1
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80020c0803ef334fcdfc340cd3337fcd
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc3300fc033cfbf3e000cf03
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 494948657
noncomputable def c494tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d7a045b596bde8116d65ef7a00234d40028076d3d00003b5b53400000032810156000e054002800058c00000000600ab2800018001560000a06bde8008d35
noncomputable def c494tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bdedad6d6539ce0000e0807adad6d653d7b6b5b596bdedad6d65ef7a8b5b5940005ad6d6501ea8b5b594f5ea2d6d65af7a8b5b594003dad6d65
noncomputable def c494tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114177158501) c494tlll c494tllr
noncomputable def c494tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf6b6b358f5e8003edaaf7a0003a8bbde8000ea2000a01c1ebbbde800068e00003b6a6580005ada382ef4e0000e0bbde8000382af7a0001a380005adac9e
noncomputable def c494tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5e8116edaaf7a045bb6abde8076edaef7a01dbb6807a8116edaef7a0023b6807a8076edaef7a000fb68f5e8008edaaf7a0023b68f5e8076eda
noncomputable def c494tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3014664404698) c494tlrl c494tlrr
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4016733946754) c494tll c494tlr
noncomputable def c494trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf7b6b5bb6bbdedad6edaef7a8b5bb6807adad6eda3d7b6b5bb6807aa2d6eda3d7a8b5bb6abde8ed6eda01ea3b5bb68f5e8ed6edaef7a3b5bb6abdea2d6eda
noncomputable def c494trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7adadacf63d7b6b6b3d8f5ea2dacf6af7a8b6b3dbbdea2dacf6af7a046b3dbbde811acf6000e8b5aba8003dad6aea3d7a046b3d807aa2dacf6
noncomputable def c494trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955083498) c494trll c494trlr
noncomputable def c494trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f23b5adacf5c8ed6b6baf72045adafbdc8116b6b00323b5adafbdc8008b6b002601dadac0578003b43ef7b6b6b3dbbd68000403af720022dacf5c8116b6b
noncomputable def c494trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bdcdad6b6bef736b5adac00cdad6b6b01f36b5adacf5cdad6b6b3d728b5adaebdca2d6b6bef723b5adac00ca2d6b6b01f28b5adafbdca2d6b6b
noncomputable def c494trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3014143077227) c494trrl c494trrr
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3014759656694) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114177158874) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb5ac8b5876b011600ec00200018000), (unpackWindows 11 3 5 0x1def6bde9ebd01ea02afbd3f4e739ce001c0028000), c494t⟩
theorem c494tlll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlll.values = true := by
  decide +kernel
theorem c494tllr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tllr.values = true := by
  decide +kernel
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114177158501) c494tlll c494tllr (by decide +kernel) c494tlll_closed c494tllr_closed
theorem c494tlrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrl.values = true := by
  decide +kernel
theorem c494tlrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrr.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3014664404698) c494tlrl c494tlrr (by decide +kernel) c494tlrl_closed c494tlrr_closed
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4016733946754) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trll.values = true := by
  decide +kernel
theorem c494trlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trlr.values = true := by
  decide +kernel
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955083498) c494trll c494trlr (by decide +kernel) c494trll_closed c494trlr_closed
theorem c494trrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrl.values = true := by
  decide +kernel
theorem c494trrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrr.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3014143077227) c494trrl c494trrr (by decide +kernel) c494trrl_closed c494trrr_closed
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3014759656694) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114177158874) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 495748657
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430df3c7ff1f0c7f3103c400d
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f200f8c3eff340323337ccd3f340f2
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f00cf033cfbf3e300ff03
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 495908657
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c37ff10034c0dfcc40f1fff3c310cc7cf1
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80320cc803e0f34fcdfc34ccdf337fcd
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0c0c3330fcc3f00cf033cfbf3e300ff03
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 556868657
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc30cf8f3efcf80f13334c3c00c3c30f0c7ccd
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1900868657
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c4cfc30f3c3c03c0030c0c3c30c3c3cfc
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303ccc3f30fc0ffcf833e3cf8c3e3337ccdf0fbc03
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 3180868657
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fcc33cfbf3e330c30f
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 5740868657
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3cc0cf03fc0cc03f00c0033cfbf3ec00c303
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f3f0ffc3f30c3c3cf0c00f
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 8300868657
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33e3cfbf3eff34c3e3337ccd3f37c3e
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffc3330fcc33f0cc0f
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 12140868657
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fcf8003f00c33eff34c3ef0f8f3e
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ff30cfc3ff0cc0f
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 15980868657
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc30cf8f3efcfbcc3
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 18540868657
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f330cf3efcfbcc3f3340f13334c3c00c3c30f0c433e
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 21100868657
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c343f1ffc4c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc030cf8f3efcf803e30f8fcd3337ccdff37c3e
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3f0ffc3fc0ccc3f30c03f
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 23660868657
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc333e033f8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 24940868657
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c0c3330fcc3f00c3033cfbf3e000ff03
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 748868657
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3ef33433efcfbc3103c4c3c00c3c30f0f0ccd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 812868657
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbccdf034ccdf0c4030f0c0c3c03c4c3e
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 877028657
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c3c00c3030f0c3c3c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef337c02f0f8f3e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 877188657
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc337031f0c7c3000c0c3030f00f1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3ef0cfc3e0cf8f020c0b302fc0b33e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 877348657
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4ccdf337c3100c3c3030f00f1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cf33ef00bc3e0cf8f3e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 877508657
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4ccdf337c3100c3c3030f00f1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333ccf3ef0f833eccfbf3e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 877828657
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbccd03c4ccdf0f0030f0c0c3cf0c7c02
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 877988657
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0c40f100c3c3030f0c0d
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 878148657
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbc023337ccdf0c4030f0c0c3c03c4c3e
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 878628657
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 878788657
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 878948657
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 879108657
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 879428657
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1f034cfc00c3c3030f3cfc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 879588657
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef3340f13334c3c00c3c30f0c7c32
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 2220868657
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c3c00c3030f0c3c3c
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3e3337ccd0cfbf3e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 6060868657
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec3c4ccdf337c3100c3c3030f00f1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333cfbf3ec0cfc33
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 8620868657
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0ffcf833e3cf8cf33337c3103c4c3c00c3c30f0f3ccd
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 9900868657
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbc0d3337ccdf0c40f100c3c3030f0c0d
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cff3ef0f833e3cf8c33
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 11180868657
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3cff3e0cf8f3ef0ccc3e3337ccdf0c4030f0c0c3c03c7c3e
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 12460868657
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3337ccd0cfbc3100c3c3030f00f1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccf300ccc33f0cfcf3
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 15020868657
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff3e0cf8f3e33cc0f13334c3c00c3c30f0c7ccd
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 16300868657
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff3e0cf8f3e33cc0f13334c3c00c3c30f0c7ccd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 18860868657
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3ff0ccf3efcf8cf3f3340f13334c3c00c3c30f0c433e
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 21420868657
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1f034cfc00c3c3030f3cfc
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3ccf3e30fbc3e0cfbf3e
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 22700868657
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff3e0cf8f3e33cc0f13334c3c00c3c30f0c7ccd
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 23980868657
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf333f8f3efcfbcfef3340f13334c3c00c3c30f0c433e
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 25260868657
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbccd0cf8f3ef0c40f100c3c3030f0ccd
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfffffcfc3ff3cc3f33fcccff
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 1068868657
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fcf8cf30cf8ccdf334f3ef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1134308657
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbfcdf3343cd3f34302
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33fcf8033f0cccf3
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 1135748657
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c83f230fbfcdf3343cd3f34332
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff333cfbf3ef0cccf3
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 1135908657
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3eff3433230f83cdfc34ccdf334fcd
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff333cfbf3ef0cc0f3
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 2476868657
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cf80f1c3c4ccd30f0c3100c3c30c0f3c31
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccfcff8ffe3cfbf3e0ffbffe
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 8876868657
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe33cfcf3fcf83fef33433e3cf8ffe
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 11436868657
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf337c3100c3c3030f00f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fffefcf83fe3ff8cf3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15276868657
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e03c4ccdf337c3c00c3c3030f3c31
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffffefcf83fe3ff8cf3
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 16556868657
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3ef334c3ef0f80f1f034c3c00c3c30f0c4ccd
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 19116868657
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbccd0cf8f3ef0c40f100c3c3030f0ccd
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 21676868657
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c3103c4ccd0ff0ffc00c3c3030f3ffc
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333fcffe3cfbf3e0ffbffe
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 24236868657
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf337c3100c3c3030f00f1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffffefcf83fe3ff8cf3
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 2540868657
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33403e30340f1c3c4ccd30c40fcc3f003c00c3c3030f3c31
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cc3333ccf3e0cfb33efcfbcf3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 6380868657
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f33cf833eccfbf3e33340f1c3c4c3c00c3c30f0c7ccd
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f333cfcf3cfcc00f
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 8940868657
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf13fc7ff1fcc40f1f3f3ffcf0c4cf1
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33e3cfbf3eff34c3e3337ccd3f37c3e
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fff333cfcf33fccccf
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 12780868657
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc0f333cfcf3f0cc3333cfbf3e00cff33
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0c3cf0f003cc0ff03ff0f
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 15340868657
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c3e03c7c0d3334cfcf3f0c3c00c3c30f0f3c31
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cccf30cf8f3efcfbcf3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 16620868657
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ccf3efcfbcf3f3340f13334c3c00c3c30f0c433e
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 19180868657
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3337ccd0cfbc3100c3c3030f00f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cccf3f3cccff
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 21740868657
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccd0fc7c3103c7c0d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcff3ffcfcff33cff3ef0cc33e30fbc3e3cfbcf3
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 24300868657
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc333e03ff8f0f33c0c400f1000c3f0300c0f0f0cd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 25580868657
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3337ccd0cfbc3100c3c3030f00f1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 51268657
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfcfcf00fc33f0ffc
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc34c0df3c43f1ffc7c0d
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e3f37fcd00fbc3e
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 247108657
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1f3c7c31f3f0ffcfff3f31
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3f37fcd0c08ccdf037f0d0337ccd
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030ff3ef0f833e3cf80fe
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 631108657
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c303030ff3e0cf8f3e000cc3eff34302f337f0d0334ccd3f37c3e
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 887108657
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c561tll c561tlr
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03cff3e0cf8f3e33f8c3eff343020f340cd3337ccd3f37c3e
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1271108657
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fcf80f30cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334302
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 119908657
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833e3f34ccdf337f0dffc7c0d0337fcd
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 183908657
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c7cfcf0f0f3cfcf3ffc
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf337c0d03c7cf1ffc7f0d
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3efcfbc3eff3430230f833e
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 247908657
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833eff37ccd3f340cdf037f0d3334002
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 439908657
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80030cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334302
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 503908657
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc4031f0c7cfc3cf3f3cfff0c3cf3c3ff03cc003030c3c30fcc3c3c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3efcfbc3e0c08c3e0cf8fcd3337ccdfc37cf1ffc7c0d0337fcd
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 567908657
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfbf3ef0f830230f833eff37ccd3f340cdf037f0d3334002
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 631908657
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80030cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334302
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 759908657
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc7cfc3cf3f3cfff0c3cf3c3ff03cc003030c3c30fcc3c3c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3ef0f830230f833e3f34ccdf337f0dffc7c0d0337fcd
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 823908657
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3ef0f830230f833e3f34ccdf337f0dffc7c0d0337fcd
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1079908657
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c572tll c572tlr
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf3efcfbc3e0c08c3e0cf8fcd3337ccdfc343f1ffc7c0d0337fcd
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1143908657
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80330cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334302
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1207908657
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fcf80330cf8c3ef0f8f3e0c08fcdff34ccdfc340cdf3340c2
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1271908657
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f33cfbc3e0cfbf3e0c08fcdff34ccdfc340cdf334c3e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 248708657
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1fff3c31fcc4cf1
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff34332c0fbccdfc340cd3334fcd
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3fe330ff3e0cfb33e3cfb0fe
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 888708657
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cff3e0cf8f3ef3f8c3eff34332f337f0d0334ccd3f37c3e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c578M : Machine 4 := unpackMachine4 121508657
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31fcf3cfcfff3c31
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337c0df3c4ff1ffc7f0d
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3eff3433230f833e
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 185508657
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cfbfcdf334fcd0337c0d0c37f0d3334032
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 249508657
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cfbf3ef0f803e30f833eff37ccd3f340cdf037f0d3334332
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 441508657
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cfbf3ef0f833230f833e3f34ccdf337f0dffc7c0d0337fcd
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 505508657
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331fcc7ffc3cf3f3cf3f3c31
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c582tll c582tlr
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e0cc8c3e0cf8fcdf3343cd0337ff1f037f0d3337fcd
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 569508657
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80c30cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334332
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 633508657
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c3033cfbc3e0cfbf3e0cc8fcdff34ccdfc340cdf334c3e
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 761508657
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f30cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334332
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 825508657
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e00f8c3e0cfbfcdf334fcd0337c0d3c37f0d3334332
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 889508657
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f30cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334332
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1081508657
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c588tll c588tlr
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e0cc8c3e0cf8fcd3337ccdfc343f1ffc7c0d0337fcd
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1145508657
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e0cc8c3e0cf8fcd3337ccdfc343f1ffc7c0d0337fcd
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1209508657
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fcf80f30cf8c3ef0f8f3e0cc8fcdff34ccdfc340cdf3343f2
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1273508657
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fcf80f30cf8c3ef0f8f3eff37ccd3f340cdf037f0d3334332
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1338308657
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf3f3cf0f003c30f033c0fc00f0f3c033000c3c30fcc3ff0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13cc7f3133c7ffc30c43fc33f3cfc3ff3c31
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f80c23f37fcd0f0bf0d3337c0dffc4c0d3c37ccd
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c00f3ffbffe0c3ccfef3fbf3e0cf8f3e03f83fe
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 7738308657
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83c23f37fcd0308c3e
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033cffe33fbcfe0ffbffe
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 14138308657
noncomputable def c594tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cfc0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c594tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcfcff3f0fc0f3f3fcfc0fcf3ff3cff0f0333cfccf030fc
noncomputable def c594tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c594tlll c594tllr
noncomputable def c594tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c7f3313fcc7ff313f0c7fc31ffff0f031fc0c4f331
noncomputable def c594tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff034f00dfc034fc0dfcfc4fff13f3c7fcf13cfc7fff1
noncomputable def c594tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c594tlrl c594tlrr
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c594tll c594tlr
noncomputable def c594trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcdfff37fccd3cf37f3cd3c337f0cdfcc34ff0dffc34fccd
noncomputable def c594trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfbfc3e0ccf8f33efc0f83c3e03f08303e3c0f8fc3e
noncomputable def c594trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c594trll c594trlr
noncomputable def c594trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfe00ff80cfe0f3f8fcfe0c3f8f0fe3fcfbff3e003fbf0fe
noncomputable def c594trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc00ff033fc03ff0fff8fffe3cffbf3fe03ffbfffe
noncomputable def c594trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c594trrl c594trrr
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c594t⟩
theorem c594tlll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlll.values = true := by
  decide +kernel
theorem c594tllr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tllr.values = true := by
  decide +kernel
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c594tlll c594tllr (by decide +kernel) c594tlll_closed c594tllr_closed
theorem c594tlrl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlrl.values = true := by
  decide +kernel
theorem c594tlrr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlrr.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c594tlrl c594tlrr (by decide +kernel) c594tlrl_closed c594tlrr_closed
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trll.values = true := by
  decide +kernel
theorem c594trlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trlr.values = true := by
  decide +kernel
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c594trll c594trlr (by decide +kernel) c594trll_closed c594trlr_closed
theorem c594trrl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trrl.values = true := by
  decide +kernel
theorem c594trrr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trrr.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c594trrl c594trrr (by decide +kernel) c594trrl_closed c594trrr_closed
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 15418308657
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c34ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf803e30fbc3eff340c23337ccd3f343c2
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0ff8ffe03f8cfef3fbffe
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 16698308657
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc00fe0c0f8333e033f800f13c334303c000c3f0303c0c403c2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 20538308657
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833eff340c23337ccd3f343c2
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0ff8ffe03f8cfef3fbffe
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 21818308657
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3e03083c2f334fcdff34c3e
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fcffe33fbcfe0ffbffe
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 23098308657
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83c23f37fcd0308c3e
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fcffe33fbcfe0ffbffe
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 123108657
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80c20f08c3ef334fcdf037f0d3337fcd
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 187108657
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03083c230f8fcdfc34ccdf337fcd
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 251108657
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80c2f334fcdff343c2
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffefffbcfefcf80fe33f83fe
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 443108657
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80c2f334fcdff343c2
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffefffbcfefcf80fe33f83fe
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 507108657
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0df0c7f31f3f3ffc00c40f1
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83c230fbc3eff343023337ccd3f340c2
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffbffe000fcfefcf80fe33f83fe
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 571108657
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf80c23f37fcd00083c2
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffe000c3fe03f8cfef3f8ffe
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 635108657
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf80c2f334fcdff343c2
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffe000c3fe03f8cfef3f8ffe
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 763108657
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0df0c7f31fcf3cfcfff00f1
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80c20f08c3e3f37fcd3337ccd0f34302
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 827108657
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c4ff1ffc40f1fff3c31fcc4cf1
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f08c3ef0fbfcd3337ccd3f340c2
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfefcf80fe33f83fe
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1083108657
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03083c230f8fcdfc34ccdf337fcd
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1147108657
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80c2f334fcdff343c2
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfefcf80fe33f83fe
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1211108657
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80c2f334fcdff343c2
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfefcf80fe33f83fe
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1275108657
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83c23f37fcd0308c3e
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccffe33fbcfe0ffbffe
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1339908657
noncomputable def c613tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f0f3c333000c3030f0c3f30
noncomputable def c613tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3cc3f333cc0f0c3cf0f0f3c
noncomputable def c613tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c613tlll c613tllr
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f0dfc34c0d3fc7ff1f034cf103c70f13cc7ffc30c7c31fcc7cf1
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c613tll c613tlr
noncomputable def c613trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f23f37fcd03c8cf2
noncomputable def c613trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccf8c3effc803ec0fbc3e
noncomputable def c613trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c613trll c613trlr
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0ff03cf0f333fffecff8ffef3f80fec3f8cfe0ff8c0f
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tlll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlll.values = true := by
  decide +kernel
theorem c613tllr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tllr.values = true := by
  decide +kernel
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c613tlll c613tllr (by decide +kernel) c613tlll_closed c613tllr_closed
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trll.values = true := by
  decide +kernel
theorem c613trlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trlr.values = true := by
  decide +kernel
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c613trll c613trlr (by decide +kernel) c613trll_closed c613trlr_closed
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 7739908657
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff13cc7f31fff0c31f0c40f1
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f230fbc3e3f37fcdfc34ccdf3340f2
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0ff8ffe03f8cfef3fbffe
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 10299908657
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803eff340f20fc8c3e
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cffe33fbcfe0ffbffe
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 14139908657
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83f23f37fcd03c8c3e
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcffe33fbcfe0ffbffe
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 15419908657
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83f23f37fcd03c8c3e
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcffe33fbcfe0ffbffe
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 16699908657
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c3f8333e03fc8f03e3ccf800f13c334303c000c3f0303c0c403f2
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff3fff830ff0f3fcf3fe03ff803fe0f3f8fcfe0cff83ffe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 20539908657
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d03c7cf1fff3c31fcc7ff1
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833e03c83f2f334fcdff3403e
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0ff8ffe03f8cfef3fbffe
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 23099908657
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83f23f37fcd03c8c3e
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcffe33fbcfe0ffbffe
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 124708657
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c7ff13037f310ff3ffcf0c40f1
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f200f8c3e3f37fcdfc34ccdf3340f2
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 188708657
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c0d0c37f0df3c7ff1f0c7f3103c400d
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f20fc8c3eff34032f3343cd3f34332
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 252708657
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80f2f334fcdff343f2
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfefcf80fe33f83fe
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 444708657
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc8c3ef0fbfcd3337ccd3f340f2
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfefcf80fe33f83fe
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 508708657
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0d0cc7f31f3f3ffcf0c40f1
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f230fbc3eff34332f3343cd3f340f2
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffbffe030fcfefcf80fe33f83fe
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 572708657
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf80f23f37fcd0cc83f2
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fe03f8cfef3f8ffe
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 636708657
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf83f23f37fcd03c8c3e
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cffe33fbcfe0ffbffe
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 764708657
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc7c31f3f0ffcfff3f31
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc8c3ef0fbfcd3337ccd3f340f2
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefcf80fe33f83fe
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 828708657
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80f2f334fcdff343f2
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefcf80fe33f83fe
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 892708657
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80f2f334fcdff343f2
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefcf80fe33f83fe
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1084708657
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c83f230f8fcdfc34ccdf337fcd
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1148708657
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c83f230f8fcdfc34ccdf337fcd
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1212708657
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80f2f334fcdff343f2
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefcf80fe33f83fe
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1276708657
noncomputable def c634tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c634tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c634tll c634tlr
noncomputable def c634trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f80f2f334fcdff343f2
noncomputable def c634trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefcf80fe33f83fe
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tll.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tlr.values = true := by
  decide +kernel
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trl.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634trr.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1340868657
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c730f1003c4f031fc0c700f130cf0033cc0cf0303c000c3f0303c0f3c33c
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ff33e0333f333efc334333e3ccfb0ccf
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 2621028657
noncomputable def c636tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0303cfc0f0c330000c3f03000cc3c330
noncomputable def c636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c7f0f1033c400f1fccf0f031fc0c4f0f1
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c636tll c636tlr
noncomputable def c636trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00bf0cd0300bc30dff3c4030d30c34f0cd
noncomputable def c636trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33c3ccf3f33ff33eff008333e3ccf80ccf
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c636t⟩
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  decide +kernel
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 2621188657
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4000d3c0c40331003c4303c0c3f3f030000c030300c3c00031
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf03c08303e0ccf8000203008f0cd00c3400cd00f340302
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 2621828657
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf80ccf3ff340c020ccf8f0cd3f334030d3fcc400f103c34f3cd
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 2621988657
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330fccc03c30000c03030fc0c3fc30
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c43c3c000c7fff0fc3c3fcf0fcfc0303c
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3340f0d0033400f13f0c4f3313fcc4030d
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c333e0fcf80c023f334f3cd3ff340302
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 2622148657
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3e0333c0c023ff3400020ccf8f0cd3f334030d3fcc400f103c34f3cd
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 2622628657
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ff00c0f0f0310c3c03cf0000c3f0300ccc033f0
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00cc80f320ccf80fcd3c3340ccd00f340c32
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 2622948657
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c80c320f0c8f0323c337f0cdfc0c8c30df0034030d3c0c40030fc0c0303c003c7c30d
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc33ff33e3c33c0ccf0ccfbf0f2fc0fbf3320ccc8f3323c3c8f33e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 2623428657
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f0f0ff3c3f3f0fccc3ff30000c3f030ff0c000f0
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f13ccc4ff31003c4f0310f0f030fc0f3f0fc31
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd03c34ff0d3c334030d3c0340c0d3f034f30d
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0ccf83f3e0033c303e3ff340032030c83c3e
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 2623588657
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf80ccf3ff340c320ccf8f0cd3f334030d3fcc400f103c34f3cd
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 2623748657
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c4f3310f0f3fff00c0f0f031ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf80ccf03fc800f200fc8333e3ff34fccd3cf340f0d003c4030d3c3340c32
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 3964868657
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf303c30f3c3cf3c3ff000c3c30fcc003c
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f130c7c31fcf3cfcfff0f31
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbfcd00fb03e3337ccdffc7c0dfc34fcd
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3033f0cf030f0c3ccf8f3efcf8cc3
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 4092868657
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f803ef334fcdff3703e
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccc33cfbf3e030fcc3
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 4284868657
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f31f3f3ffcf0c40f1
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00fb03e30f8fcdfc34ccdf337fcd
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30c0cf333c0c3ccf8f3efcf8cc3
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 4476868657
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c4f3310f0f3fff00c0f0f031ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c0ccf0300c3f3e0000c03030ccf8ffcd00cf8fccd003c4f0cd3cf340f3e
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 4604868657
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f803ef334fcdff3703e
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccf33cfbf3e03cfcf3
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 4668868657
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dffc4c0df0340f1fff3c31fcc7cf1
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec0f8c3ef0fbfcd3337ccd3f3403e
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccf33cfbf3e03cfcf3
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 4732868657
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f803ef334fcdff3703e
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccf33cfbf3e03cfcf3
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 4924868657
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffcf3f03fc3ff3c31
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f803ec0f8c3ef334fcdf037f0d3337fcd
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cc0cf333c0f3ccf8f3efcf8cf3
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
