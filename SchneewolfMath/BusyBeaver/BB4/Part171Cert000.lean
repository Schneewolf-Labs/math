import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def c0M : Machine 4 := unpackMachine4 403917257
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd033340031030c400f10f0c03330000c03030030c0000c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330c030330c0cc0c30f038c0030f00833020c038cc03
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 403973257
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3b00330380fd3008cce03c430c00c43f000c0c3000303f1
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 403981257
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b00303f4c02303803103c400c00c0c300c303f1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 8275845257
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 9555845257
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0f100c000c00c4c02
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 10835845257
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc0e000f00303c400200c000c00c4c02
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 21075845257
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fccce3008c0ec00c03103c400c00c00f00c303f1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 22355845257
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f100c000c00c4c02
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 23635845257
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ec00cc0303c4c0200c000c00c40c2
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 723909257
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c700c00c0c300030c0c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cf302c334c020c08f02
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 723973257
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4f0c0c3330c00c4ff000303f000c0c30cfc300c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0cfcce3038cce3f383fdcff40fdcfc4ff1c3f4c02
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 723981257
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f0c00c40f1c03030c00c0c30003330c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333038ccef33b0fdcfc4ff103f4c02
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 723997257
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7ccc00c7031c033c0c00c0c300030ccc
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f3303b03303f70fd3008cf3
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1043853257
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc00d0f34c02033003100c0cf000300f1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1043861257
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf0003000d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1043909257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc403103c400c00c0cf00fc030c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303cccce30083023038fce
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1043933257
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313030ccc00c400c00c0c3033c300c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff4c02303b0fdc3c703d03f43fd
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1043941257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c400c00c0cf0f3c0031
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02303bffdf3f43fd3ff4c02
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1043949257
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fd3008c0e0c3003100c0cf000300f1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1043973257
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3b03330383fd3008cce03c430c00c43f000c0cf000303f1
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1043981257
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccc0e0ff4c02333803103c400c00c0cf00c303f1
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1043997257
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3b03330383fd3008cce03c430c00c43f000c0cf000303f1
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 12691845257
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc200c433100c033000300f1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0f3c03f30f30cf3333c380cec0ccf33
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 25491845257
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc23038c023c08cc200c433100c033000300f1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcff3c0ff33fc3cccf30f3b033cccf3f3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 5075845257
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f100c70310cc400cc03033000c3030ccc0c0c
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe3038cc20f08fc20c08f0233c400230080c2
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf33303383ce0c38f0efc38033
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0fcf3f33fcc30f
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 11475845257
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cfc0cc0f333ccc020c0803100c000c03c4c0e
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 21715845257
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3ff3f38c0e333b0330fc403103c400c00c03f00c30c02
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 22995845257
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30ffcfce3038ccec0cc0f10fc430c00c000c00c4c02
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 24275845257
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc0ec0cccf303c4c0200c000c00c43c2
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 724477257
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4c0c00c000cc033c0c
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333ccc0e00f703d30080f3
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 11028645257
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303cc0ef00800e00cc0f1000803100c000c30c4c02
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 23828645257
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33002003083cf1003c430f10c0080031300c4300c000c0000c0f030c331
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f00ccc003f300fc300e3c0383cc2cc3080cc2cf308f30e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 23956645257
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff0fc3333038cce33cc0f1300830c00c000c00c40c2
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 25044645257
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4c0c00c000cc033c0c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f33008c0e03cccf3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 20500997257
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c3003103c43f000c3c3033c000c
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f03fccce0f34c323038fce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1301037257
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3cc320fc4ccd303830c00c40f000c3c3000300f1
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 2581037257
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3334c32303803100c3c3000300f1
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 3861037257
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303830f30cb0f133340f2c0c4c0c00c400c00c3c30c0300f1
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 7701037257
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31030c4fff03f3c0f3f000030f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0fcc8300e0f03830320f0c833cd0c3343ccd0ff343332
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 8981037257
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1000300031030c4f3f0000c0f0303c3c0fff0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c300e00c3c33320cf343fcd0c0c83f32
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15381037257
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccffc0e0cfcc3233c4ccd30380f100c7031c030030f0c000c30330f1
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 16661037257
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c700c00c3c300033c0c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffcf2f334c3233c8c0e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 21781037257
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1f00c40331f0cc40c0c3f030000c000c0f0303c0300031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0cfc300e0cc3bf30ecc0c830f20c33730cd0c0cb30f2
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 23061037257
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c700f1303c70031fcc300031003c7330cf0030330cc003000303c0c0000c30030f30c
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cff033f30cff300eff3c8300e00cff3cf2f33c83cf2c33cb30cd0c0c80cf2333c8fcf2
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 23061077257
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0fccfd30c8c0e0c3003100c3c3000300f1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 3861117257
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40cf100cc40031f00c7c33103030000c3c0300330000c0f030f0cc0fc0c
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff0f3c00ce0cc3bf30ec033830f2cc3c830320c3f730fdcc0c8300e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 15381117257
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c32303803100c3c3000300f1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 16661117257
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0ffccfd30c8c0e0c3003100c3c3000300f1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 20501117257
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383ff3038cfd30c8cce03c430c00c43f000c3c3000303f1
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 21781117257
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0ffcc0e33f4c32333803103c400c00c3c300c303f1
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 469493257
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380f100c000c00c4c0d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 469509257
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c800e30380f100c000c00c4c0d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 469573257
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333bc0330c803d30f4c0e03c40cc00c400c00c00f00c303f1
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 469581257
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc0303f4c3230380f10fc430c00c000c00c4c3d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 533445257
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c0e00c403000300f1
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 8277445257
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ef00c0f100c000c00c4c32
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 10837445257
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038c0ef00c0f100c000c00c4c32
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 23637445257
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f130c8f320c3003100c03300030331
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff00ff033c380ce333bcc3
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 725493257
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc323038ccd03c70f1f337f0ccc30f0cc030030f0c000c0c30031
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 725501257
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d6f39ce7c1b5b80739f02d6e39ce7c1b5b8e739f02d6e000e7c1b5b80039f000000000603674800018000000029c50b5b80739f0
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a39f31540004f988350001cc41ae40028e7cc5503b601f3075db38003e250000000ca04000731028100013e620540070000da9
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1880069978608) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00014380dace73e5d001c3e621b40ed8000382016a39cf9740da8e73e5d001b39f315405a8073e5d036a01cf97405ace73e5d
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x36b39f2f8c05a8e7cbe3036a39f2f8c05ace7cbe376ce000120c05a807cbe3001a3e62b08002cf98ac2001b3e62b080da807cbe3
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687442626) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753388629) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273e0e7c00f93e607cc4e731ce601cc0018000), (unpackWindows 8 3 5 0x3b606d405a800e001aed9c0028000), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1880069978608) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687442626) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753388629) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 725573257
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7fcc0f30fcc00c7ff000303f000c3c303fc030c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e333b3fd3ff7cfdc3f4cfd0ff7ffd
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 725581257
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc430c00c3c300030031
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccce3f38c320ff4ffdfff4c0e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 725589257
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf38f0330c038f0fd0c0c830ce003c40f0c000c4000c000c3f03000c3003f1
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1045477257
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c730c3c30ccc003300c00c00f0c3c030c
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccef338033c034c320fc73f13fc4c0e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1045517257
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc00c430c00c00f000300cc
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccc0e003700d30c8cce
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1045573257
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccce3f38c32c0f43fd30380f13330031003003033c03f00c303f1
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1045597257
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f3003103c430c00c03f00030ccc
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3bc3333ccc0e03f43fd30c8cce
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1109493257
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333334c32303803100c000c0c300f1
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1109501257
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd00c340f0d0c3340c31000c0000c000c400f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0f33cfcc300e0c0c833320fcc8f033
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1109509257
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c320ccc83fcd0f33433cd0c0c80c31003c4000c000c00c30000c430cd
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccfff33fcccf0f33f3ccf0333f0cc030e0c0383c0e03c38f333
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1109573257
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccce3f38c3233f43fd30383f100c40f10c300300fc000c0f300fd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1109581257
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcef0ccc0e0ff4c3233380f10fc430c00c000c00c4cfd
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1173445257
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e333803100c000c0c300f1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 8917445257
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30c8c0ef0cc03100c000c0c300f1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 11477445257
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c38f3233c8ff20cc40f100c000c00c4c32
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 24277445257
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff23038f320fc4c3233c80310cc400c00c03300c300f1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3ccfce33383cef0cfff3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 213797257
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333800330c800d00c8c0e03c40cc00c400c00c00f00c303f1
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 533797257
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333800330c800d00c8c0e03c40cc00c400c00c00f00c303f1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1045797257
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce00ccc320fc400d30380cc00c400c00c00f00c300f1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1173797257
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333338fce03c800d30c8c0e03c40cc00c400c00c03f00c303f1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 789997257
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f13033c0c00c000cc030031
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0e03370cd30cbc0e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 726077257
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f030ccc00c000cc033ccc
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33038cf303f70fd30cbcf3
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 10326245257
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f130c803100c000c0c30331
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f380c3033cf0e33c8ff23038cce
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 10966245257
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8c0f1f03c400f1000c70031c03c4f30c0cc33330c30030003000033000cf0033f30c
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cfff3cc00cfcf3cfccf30f3ccfcf3c33cf300e033cfc332c0cc8c3320c038ccf3
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 18454245257
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303bc0330fc0f100c000c00c4c32
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 19094245257
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc0e333bc3300c40f100c000c0c30c32
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 723893277
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c700f1033c43c0cc3030cc0c003c4300c00033000cc0cc000300c0c0033030cc00c0c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf0033003ccf30e0cc3b330e000ccc30200c0b0302000083cf10033700cd30008300e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 723909277
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033700c00c0c300030c0c
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c0e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 723997277
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc002c038c0e33300f100c0c3000300fd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 18963845277
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc3330380c20038cce0fc40cc03c400c00c00f00c30002
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 19091845277
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc200f080cf100008030203030030c000c003300003000f1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc30330cc3800ce0c338f033
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 724797277
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc002c038c0e33300f100c0c3000300fd
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 8468645277
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e00cc0f100c000c30c4002
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 11028645277
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e303803303c400200c000c30c7c02
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 21268645277
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330ffc020038c0e30c40f100c000c0330002
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23828645277
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10008c3100c03300030f31
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03330fcf0efc0bcc230380ce
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 85037277
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc4f0c0c3330c03c400cc0300f000c0c30c3c0c0c
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0fcce3038cce0c0f03203cb0cd3fc40cd00cb0f2
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 149037277
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03230380f100c0c3000300cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 213037277
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c700c00c0c300030c0c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0f200cb03203c8c0e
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
noncomputable def c99M : Machine 4 := unpackMachine4 405037277
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c383030cc83cd00c8c0e03c4ff00030f3000c0c3033c00cd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 789037277
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c030c0c00c0c300033c0c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ec334032c0cbc0e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 853037277
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033700c00c0c300033c0c
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333cccc0ec0c8cf2f3c8333
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1045037277
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ccc3300c3fc000c30300f0c3c0c3000c30303cc0cf0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0fc73f13fc40f1c3c4ccc03330cc3f30cf1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e0fcb3f2c03b33203cb032cf340320ccb0f2
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf333f3bfce0cccccef33bf0ecc38f0ec33b3ce
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1109037277
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c383330cc83cd00c8c0e03c4ff00030f3000c0c3033c00cd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1173037277
noncomputable def c104tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c104tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc333f00ffc33cf00c3c330f00f3c033f0
noncomputable def c104tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c104tlll c104tllr
noncomputable def c104tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3303f0ccfc30330ccc0300c0ccf033330c
noncomputable def c104tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cf1ccf333fcc003c400cd
noncomputable def c104tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c104tlrl c104tlrr
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c104tll c104tlr
noncomputable def c104trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80c32330c8003230f340fcd33f34c032
noncomputable def c104trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038c3f233fc80cf203cc8cf32303c8ccf2
noncomputable def c104trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c104trll c104trlr
noncomputable def c104trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33383f0e30338330e330383c0e30c38cf0e
noncomputable def c104trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc333330f38cfce00ccf3333
noncomputable def c104trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c104trrl c104trrr
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c104t⟩
theorem c104tlll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlll.values = true := by
  decide +kernel
theorem c104tllr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tllr.values = true := by
  decide +kernel
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c104tlll c104tllr (by decide +kernel) c104tlll_closed c104tllr_closed
theorem c104tlrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrl.values = true := by
  decide +kernel
theorem c104tlrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlrr.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c104tlrl c104tlrr (by decide +kernel) c104tlrl_closed c104tlrr_closed
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trll.values = true := by
  decide +kernel
theorem c104trlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trlr.values = true := by
  decide +kernel
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c104trll c104trlr (by decide +kernel) c104trll_closed c104trlr_closed
theorem c104trrl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrl.values = true := by
  decide +kernel
theorem c104trrr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trrr.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c104trrl c104trrr (by decide +kernel) c104trrl_closed c104trrr_closed
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 85117277
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0320038c0e03300f100c0c3000300fd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 213117277
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff00030f3000c0c300cc0cf0
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce0f38c0e0ff40320cc8f0e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 405117277
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33038f0e00c80fd0ff43320030cf03fc033000c0c303cc00f1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 725117277
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc032c038c0e33300f100c0c3000300fd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 853117277
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f730c3c300f1c030c0c00c0c30003030c
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcce0fcf3f3c3c8c0e00cb03203c8cce
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1045117277
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0c0c3000ccfc0ff0c030f3033c033000c0c30ccc03f0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f73f133c43f13fc4fcc03c43cc3c30ccccf330f1
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ecc3b00e0fcb3f2303b33203cb032cff40320ccb0f2
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff33f3bfce0fcfcce0f3b0cefc380ce333b3ce
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1109117277
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3300c303030c33c0ff000c0c303cc000c
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ff103f70fdc3c43f13330fcc03c73f1
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383f2cfcb00eccc80f200cb0320ccb0f2
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffce0fcf3f3f33b3ce3c3b0ce3338fce
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1173117277
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ccc3f300f133c0ff000c0c303cc000c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf0ec33b3cec038c0e00c83320fcb30e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 725501277
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc31003c4030dfc0300c31000c0f03000030fc31
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3033cc0ccf0f30cccbf332cc3340032f00c8300e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 725509277
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c334fff03f3c0f3f000030f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f3303c3830330f0cc300e0f03800320cf343fcd030c8030e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 725573277
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c430fd003c403ccf0f300cf103030000c3c0300330000c0f030f0cc0fc0c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cc30330033b00cecc0cc300e0cc380332000cbc032f0ccbf30e
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 725589277
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4f0cc003c4000c000c0f03003cc00c0c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc03ce0c0cc300e000c80f32f00383f0e
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1109493277
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccc0e3c38f3300c80cd0f3400c00c033003c4332
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1109517277
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30cccf0e30ccf330cc83cd00c80f100c000c0334c0e
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1173445277
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3330380320cc800c00c033003c4f0e
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 23188645297
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000c30303c4c0200c000c00c40c2
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 149013297
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33334c32303803103c400c00c3c300c3000d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 149021297
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1000300031030c4f3f0000c0f0303c3c0fff0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccc83f320c0383fcd03c3430cd0cf343032
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 149029297
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd66b6975ea54828003b1d868a000ec7410d0000281cd603b4bba2aa400002810000000ca0759ada4c83ccd543b4ba800005a4c83cd66a00014300000000180414e00006034538000180000000320500080ed2ee8
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd603b4b4cc0080000d3300203b4b4cf3578ed267686b2000eb680078ed2676cd54000100c10d0076916000a000183aaa40076916520a0000e0b59ada5d7c1043401db326b0d0076cc9868a0000e0ab0d0076916
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94754753) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b480018000), (unpackWindows 11 3 5 0x1586810d4359d66b9ac000866aaaa910d154828000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94754753) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 149101297
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f100f430c00c3c300030031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c003030ccce0ff4c323038fce
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 149109297
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3033000c0c0300c0cc3cc0cf30000c0f03003cc0000c
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c700f1033c70cf1000c700310f030030cc0c3000f1
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc3b00f20c0383f0e0c3f4303200fc703f1000f400f2
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc303c0f0f0333c0c00030c33803cec0f38c003
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xccc00), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 150085297
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c0c330e0c0c8300e003380031003c4000c000c00330030300cf1
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 7830245297
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030033c330e0c0c8300e0000c0031003c4000c000c00330030300cf1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 11670245297
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30380030c0c0f100c000c00c4c32
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 213013297
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c700f1033c43c0cc3030cc0c003c4300c00033000cc0cc000300c0c0033030cc00c0c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0c0303c0c0c0003ccc38f30e3000c300e003cb00f2000c83cf10033700cdc00c8330e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 213021297
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc700c00c0c300033c0c
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3c8c0e000c032c3c40cdc334cf2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 213037297
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033700c00c0c300030c0c
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c00303cb0f2303b003
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 213093297
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cc3033000c30fc0000c0c030c33000fc00330000c03030c0cc303f0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c40ff1033c70cf1333c43f0c003c70f0c0f0300f0c33c3300f1
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f30ec03c8300e0cc380032c00c800fd33fc43ff1c03f400f2
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f0cc3c3c0c0cc30300f0c00033000f33cec033833ce3cf380303
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 213101297
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cc0e00c800e33380f10fc400c00c0c300c300fd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 213117297
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c00033000c0c0330330000c0303000cc0c330
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdc33c4ccf10f3c700f1330303c0c003c40cf1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199692) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce0cc3b330e3cc3b00f2000cb0032003c8300e
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0c03c3c0f0f03030000cc00300c0cc303
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199692) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 469013297
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f3100c4c31f0c430c3c3000c00c3c30f033f0c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33038003c00fc3233cbccd03c4ccd30cbcf2
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 469021297
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000cf323334fcd30c8c0e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 469029297
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c00c7cf000c3c30fcc3ff0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000cc0e3f34c323cc830e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 469109297
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc000c00c7f3000c3c300cc3cf0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000cc0e3ff4c323cc8f0e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 469493297
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c8c0e000c0f100c000c00c4c0d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 469509297
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e303800303c4c0d00c000c00c4c32
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 469589297
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3d3cf403100c033000300f1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c303fc0c0033038f0e033bc03
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 533021297
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0fcf0ff3c0f0f03fcc3ff30fc3c0f3303f0c3fc30fc0c000300c0c0f0300f0c3f330
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d00c34330d003c40c3100cc40c0d3fc30fc0c3cc30000c3ffc3fff03c0300031
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc8fc320ccc8f032000c830320f0c83fcd0cf34f3cd0f33400cd0c334f0cd3f334ffcd
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfc3f330fc3c3f3c0fcc03f0c0fc0c3f000c3c0e0000c3cf23fcc830f20c0380c03
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 726101297
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1030300031003c430f0000c0303000cc0000c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc00ce000cc300e0033403cd0c0c8330e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 723253297
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33330380cd0f34f0e0030cf03fc033000c0c303cc00f1
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 723421297
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc2303b0cdc3c40cd330bf31ccc4f31c03003030c000c0cc40f1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 723581297
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc7c310cc7331c03303100c0c300030c31
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc2f308c0ec334c02c3c700d0337c02
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 723741297
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc2c038c0e0cc40f100c0c3000300cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 724221297
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc730c3c30331c030c0c00c0c30003030c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3330bcc2c3c40cdc334c0e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 724541297
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c400c0cc4cf000c0c303cc0ff0
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00ccc0e0f34cc23f0830e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 725021297
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc700c00c0c300033c0c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cccf2c3c40cdc337cf2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 725181297
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf23038c32f0340cdf0c800d0cc40f100c403030c000cf0c4c0d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 725341297
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31c030c0c00c0c300033c0c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cccf2c3c40cdc337cf2
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 726141297
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc000c0cc4f3000c0c300cc0cf0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00ccc0e0f34cf23fc8f0e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 723429297
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc4f0c0c3330c03c400cc0300f000c0c30c3c0c0c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033333bccec0cf3023c0b0cd3fc40cd0c08c0e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 723589297
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc30230380f100c0c3000300cd
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 723749297
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0c20038c0e03c40cd00c0c300030302
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 723909297
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c700c00c0c300030c0c
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 724229297
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33330383cd0c08f0e03c4ff00030f3000c0c3033c00cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 725189297
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c030c0c00c0c300033c0c
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00ccf32c334332cccbf32
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 725349297
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdc030c0c00c0c300033c0c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cccf2ccc8f32fccbcf2
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 725509297
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033700c00c0c300033c0c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc0eccc8f32fcc8033
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 725989297
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33330383cd0cc8f0e03c4ff00030f3000c0c3033c00cd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 726181297
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c730c3c33f0cc030c0c00c0c30003030c
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfcce00cf033f0c8c0e30f40fdc3f4cce
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 23763317297
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff400c03c40fd3cc0cf000c0c300cc0ff0
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0333c380ce0f38333
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part171
