import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c0M : Machine 4 := unpackMachine4 403944997
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc023038003030403d00c0c3000300fd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 403945137
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c03d03f4c0200f00c100c0c3003c03c1
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 8093544817
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0ec00c03d00c0c3003040fd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 10653544817
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003cc02303800300f40fd00c0c300304002
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 11933544817
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000f00300f40fd00c0c300304c02
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 20893544817
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fc0fd3008c0e03043c100c0c3003c003d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 23453544817
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2303b00300f40fd00c0c300304c02
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 435944877
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb00303f4c0200f80c10f040f000c0c30033003d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 435944957
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c3e0c040c100c0c30033003d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 435944997
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f40cfd00304003d030f43330003300c30000c030300f0c00ccc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c33330ccc0300c0cc3030f0f8333e0f00833020c0f8c003
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 435945137
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333f8ffe30080fd0ff4c3e0f043fc03043f000c0c3003f003d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 435945157
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c3e03043c100c0c3003f003d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 11962344817
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c020cc080cfd030f400fd0c0083330003040c30000c030300f0c0003d
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333cc0c300c0cc3033330c0cfe3000c333e0c0f83c3e003f8cc03
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 4285544817
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13cc00c1c30433000c303030c3330
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0800230080fdc0f433dccf70fd
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf8003c00cc3e0308cc200f833e
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033f00f030f0c3003c30f
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 8125544817
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f433d03f4f3000c0c300cc00c1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f00fcc3f0033308c3e3cfb303
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 10685544817
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0833d03f4c023cc00c100c0c300cc003d
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fc00f3033308c3e3cf80c3
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 11965544817
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0083c02030f400fd033f43330003040c30000c030300f0c0003d
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333cc3033030cccc33000ccc030c0f83c3e0ccf80303
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 20925544817
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc00c0ff33f8c0230f8ffe03f43c100f43f000c0c3003043fd
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 23485544817
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230fb00300f40fd00c0c300304c02
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8256744817
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc0300f40300304c02
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 10816744817
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000f003300c00200c00c100f4c02
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 21063144817
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0403dc3043c1cf04001c0070f000c00f033c00c1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccec00cc03cff4c0203f70fd0ff4c0e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 21066344817
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcf04fc100f40c1c3070f000c00f033c03c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f000f003300f00e303b002cff40023008cce
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 21069544817
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b0030f0403d00c00f003040fd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 21079144817
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b0030f0403d00c00f003040fd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 21082344817
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c03f000c00e303b003000803d03f40c100c00f00f04c02
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 21085544817
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b0030f0403d00c00f003040fd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 21091944817
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00f04003d003f400f0000c0f030fc0c000c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0030c00cf03efc3f430020c0fbf03e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 21095144817
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x107b4806b2900002010000000c806442000020100000000600000220f690210800008065220000201
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x80441ebc8b300004030116002206c04580003025d640002484002220f5b522ea00225040458110abe
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872333) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x220883c0040000), (unpackWindows 9 3 5 0x11755d655948045ca44910842100020000), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872333) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 21111144817
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0230fb0030f0403d00c00f003040fd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21114344817
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fd0ff4c0203043c100c00f00fc003d
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff300c03f03fcffe03f8cfe0ffb003
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 21117544817
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403d03f40c100c00f00fc03c1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff00330f8cfe3ff8c03
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 22336744817
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc0300f40300304c02
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 23616744817
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c00c100f40c2
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 723945137
noncomputable def c34tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0003c030f0cc3c33330000c33030cf0c33f30
noncomputable def c34tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f0003c300f03ff0cf3c033f0ccfc33ff0
noncomputable def c34tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c34tlll c34tllr
noncomputable def c34tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc03cf0cf3ccfcf0c33c330f33c3c00cf3333c
noncomputable def c34tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf073ffc0030733fc333f33cfc30ff0cffc
noncomputable def c34tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c34tlrl c34tlrr
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c34tll c34tlr
noncomputable def c34trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40cfd030f400fd303f4ccfd
noncomputable def c34trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300e0f00833020fc0b300e
noncomputable def c34trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c34trll c34trlr
noncomputable def c34trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf3b30ce0fc3b3f0e0c3383cce
noncomputable def c34trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fcccf33300cccc3330cccc0f3
noncomputable def c34trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c34trrl c34trrr
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c34t⟩
theorem c34tlll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlll.values = true := by
  decide +kernel
theorem c34tllr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tllr.values = true := by
  decide +kernel
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c34tlll c34tllr (by decide +kernel) c34tlll_closed c34tllr_closed
theorem c34tlrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrl.values = true := by
  decide +kernel
theorem c34tlrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrr.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c34tlrl c34tlrr (by decide +kernel) c34tlrl_closed c34tlrr_closed
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trll.values = true := by
  decide +kernel
theorem c34trlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trlr.values = true := by
  decide +kernel
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c34trll c34trlr (by decide +kernel) c34trll_closed c34trlr_closed
theorem c34trrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrl.values = true := by
  decide +kernel
theorem c34trrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrr.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c34trrl c34trrr (by decide +kernel) c34trrl_closed c34trrr_closed
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 8413544817
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00f30080fdc3f4c0e00f70c13304c3000c3030030703d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 21213544817
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x98c4d6f40024d935bd0008cc4d6f400232758ad000800016348b30003ba50008064d6f4000326f2010116064ea6000000032010000cc4de400000000180599200006000004d9379000018c4de40000626f201
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22cc003277c00263189af0008c9b271c0024d989af22cc000120c00201989af0008cc626bc04881936560116cc63138045e318c4e0116066313966b800060e01160033138045b26cc4e01173663138048cd93656
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656264962) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c6198c4d9803318c4d989cd930326c9b00060000), (unpackWindows 4 3 5 0x11645980020000), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656264962) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 755944877
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3300c1c3070f000c0c3003c00cc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e30fb0fd3f0403d03f4c02
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 755944957
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e03f70c100f70fd3c04301cc040cc00c0c30c3300c1
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 755944977
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc333c0c0cc33300ccf3c0300c0f0300cf00c3c330f0cccc00030cc0c33c30003c03cf0
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f400fd303f4003d0030403c1030f403cc0f3333ccc03330c0cc0c33330cc33330c3cc
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0f8cc3e0f0fb303e300f8303e030f83f020cc080f020f00803fd30ff4300200c08003e
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fccccf300fccc0f330ccc00f3033ccc0330f3fb3cfe0c3f8c33e0ccfb333ecc3f8cc33
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 755945137
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c10ff33fc0304ff003f03f000c0c30cfc30fc
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec0ccc0230f8cfec3f43fd3f0403d03f73fd
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 755945157
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e03f4fc100f70fd0f040c1c3040fc00c0c30c3f33c1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 3322344817
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f70c100c0c30030403d
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c0fecf08fc230fb0fe
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 4602344817
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0fd0008c02c30403d00c0c3003040fd
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033c0cc00f30f80fecf08fc200fb0fe
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 5882344817
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fd300b0c100c0c30030403d
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033f0fe3f08c3e03f8033
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 8442344817
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x371520100080001634045b718af001178c62bc00000003201011606e2b600458018af0000000006016648000180000186e2ae00458318af0
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2030d9c60008dc3671966d800068e000186cdc4804581b3b1a000806e175400261b85d500080c562b400237158ad00098c562b40458000302
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597805776293) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45e30de6222cc00367b8045800de6201160c37988045b70de6201220c61b58048b7186d601220061b5804881b86d6012386e1b58048e3186d6
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7370dc4f001d8c3713c8be6318c3722ec003713c007030dc4f22f986e30dc8be0318c3722f800030dc8be0018c3722f806e30dc8be3718c37
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597805761667) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 640735686) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18c61b8c0318c37006e000c630d6e1a0c340068000), (unpackWindows 4 3 5 0x11645980020000), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597805776293) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597805761667) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 640735686) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 9722344817
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fdcc04f0100c0c300c040c1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3fb033033cc3e0f0b3c23f080fe
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 16122344817
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fdc3f4c02c30403d00c0c300304c3d
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3fb03303fcc3ecf08fc2ff080fe
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 17402344817
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f70c100c0c30030403d
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fecf08fc230fb0fe
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 18682344817
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f40fdc3f40c100c0c30f0c30c1
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8fc230083c2cf0bfc2
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffffb033f0cf3fe33fbcfe0ff8ffe
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21242344817
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fd00f73c13f040fdc304ff003043f000c0c30cfc03c1
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0cf3fe3ff80ff33f80fec3f8fc20f0b3c230f83fe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 22522344817
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4fc100f40fdc3043c100c0c3003073c1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3fb03303fcc3e0f0b3c23f080fe
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8445544817
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804000364f20101160b5aba0045cad6ae801176b5aba004581b2a980116005aba000049b2790000000006016648000180000166c9e40045b656ae8
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1160037528045b64dd4a000966c96f4045800030259b20001a380025ad58ad000806c96f400202d58ad22cc000f29400236558ad00092b562b400249b25bd
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872333) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22cc000120c8bd0000b3701220b59b58048cad66d601236b59b58048d9b26d601220059b5804881b26d601172b37528045dacdd4a012326c9b58048b6566d6
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x96b3651c8b3000d9670008d93651c00202cd94700092b3651c8bd02d6b3722f52b5acdc8bd0016b3722f526cacdc8bd59b2b3722f4d95acdc8bd5ad6b37
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600491895607) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18659204426) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d6b4ad605acd95800b59b2936406cad66cacd059ad9340068000), (unpackWindows 4 3 5 0x11645980020000), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872333) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600491895607) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18659204426) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 9725544817
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cf30080fdc3f4c3ec304f01030430100c0c30cc0403d
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21245544817
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd0f073c13f04ff003043f000c0c30cfc30c1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03303ff0ff30f8cfe0ff73fd3008ffe
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 22525544817
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff30080fdc3f4c3e3f043c1cf040c100c0c30c30403d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 23805544817
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf08c3ec3f403d03f40c100c0c30c304c02
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1027944837
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fdcff4c0203070c100c0cf0c03003d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1027944857
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b0330ff73fd30080c1c30700c00c0cf0000403d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1027944877
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f04cf0c0300f000c3030c3c00c1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccc023038cce0ff73fdc0f40fdc3f4002
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1027944897
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc1c3c0cf000c303003c300c
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccc023038ccec3f43fd00f703d03f73fd
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1027944937
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c13304cf000c303030c300c
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e333b3fd03f70fd0ff4c02
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1027944957
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333b033cff403d0ff4c020307001300700c00c0cf000070c1
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1027944977
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233380c100c0cf0c03003d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1027944997
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30bf46517c8c2f1b9464b08bf46517c80009b9464b08bc465192cc2f119464b08bc6e5192cc55800038917858009b98255800038900006e5118000000000600000465118001160026e60002465192c
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30bc0137aad000804deab48bc0137aad000919456340004a23201000800016340026e5158dc2fc0001fc08bc039b954c2f00e6e5530bf039b7c8c2fdb945f208bf039b7c800080e6e5500000003201
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601142663112) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1785ca32f465e160000c08045ca32f465e17cdbf1e5785ca2fc790117cdbf1e404580003025e16003f1e48bc039b5bdc2f00e6d6f48bc6e515bd22f119456f70bc46515bdc2f1b9456f4045ca2fc79
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x117cdca38d785f3728e3011728ca38c04a801cdb35e2a00736cd785ca328e3000128ca24c8b30000483c2cc000120d78a800965e5e17cdcbd1804a800965e5e160073db80007372893
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18777321286) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3349000750525) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x380e6f9b94a32dca319440048000), (unpackWindows 8 3 5 0xc2f045e178a80955e16022c0020000), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601142663112) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18777321286) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3349000750525) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1027945037
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c13304cf000c303030c303c
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e333b3fd03f70fd0ff4c02
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1027945057
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333b033cff403d0ff4c020307001300703c00c0cf000070c1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1027945077
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fdcff4c0203070c100c0cf0c0f003d
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1027945137
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233380c100c0cf0c0f003d
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1027945157
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec0cf3fdc0f43fd300b0c1330703c00c0cf0030403d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1027945197
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103043fccff30c1c0f33f03fc0cf000c30300fc30fc
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c0cccce3f38cf330083fdcff40fd00f703dc3f4c0e
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 1031144817
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0cc3fdcff4c02c30403d00c0cf0030703d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1034344817
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f43c1cf04fc133c00c100c00f0c3c30c1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0e3338033c008c020ff73fd000b00e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 2317544817
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3fd3008ccec30403d00c0cf003043fd
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 15117544817
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333b03330083fdcff4c0e03f70c100f4cf000c0c3003070fd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1043944837
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333b03330080fd0ff4c0e0f0430c0304cf000c00f0003003d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1043944857
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233380c100c0cf00c3003d
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1043944897
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c300c10f043f000c00f033c000c
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cf03303cccce0ff4c023038fce
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1043944937
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff43002030f400c1000f403fd00c3033f00ffc030f0000c00c300f3c00f0c
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3303ccc33333cccccf3300cc33ce0ff3830ce0cc083f020f338cc33
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1043944957
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce300cc003d00ff43002030040301000c030f000c3000c1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1043944977
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c03c303ff0000300c0c033c03cf0000c000f00c3c033f0
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30080ffd000083002003f40cfd00f04003d030f403fd
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce000cc30ce0f33833ce0f038330e0cc083f020c0383f0e
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc0f3333ccc3f330ccc0f33030cccc3300ccccf33
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1043944997
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30000c03030030c0f3c033f0000c000f00c3c03ff0
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0200ff40ffd0c00800fd00f04003d030f40cfd
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0c3383cce0cf38330e0fc08300e0f0383f0e
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fccc333300cc0c33330cccf33
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1043945037
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233380c100c0cf00cf003d
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1043945057
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333b033cff703d0ff4c0233040c1c30433c00c0cf0ccf003d
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1043945137
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c0cfc03ff0000f00cf0000c000f00c3c03cf0
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003f40cfd00ff4003d03cf000c100f040c3d
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0cc383f0e0c338300e0f00833020fc083c0e
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3303ccccf330fccc3330ff38c033330cccf33
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1043945197
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033033cc30ce00ff430020f33800c103f0403f0000c030f000cf0003d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 2327144817
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f330b3fd3008cceccf403d0cf40c100c0cf0c3043fd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 15127144817
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00f703d0cf40c100c0c3033c30c1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3038ccec0ccc02c3f43fdcff4cc2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1050344817
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d030f43ff00030403c1033c03cf0000c000f00c3c033f0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x383c020cc083f02000083002033f403fd03ff40c02
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce000cc30ce0f33833ce0cc380f0e030383c0e00c383f0e
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc0f3333ccc3f330ccc0f33030cccc3300ccccf33
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 2333544817
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3338c02303b03303f43c100f4cf000c00f003043fd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 4893544817
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403d03f40c100c00f033c03c1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f033003ccce30080c23038033
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 8733544817
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc230080fd0ff4f0200f4ff00304f3000c0c3033c033d
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3ccfce3c38ccec0cf3f3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 11293544817
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc23c08cc200080fd0ff4c0200f40c10f04cf000c00f03fc033d
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3f3003c30fcccf0330cccfce3c38cce00cf0f3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 12573544817
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f400c100f04003d0f3c033f0000c000f00c3c03ff0
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0cc083f020c0383002033f403fd03ff43c02
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c93tll c93tlr
noncomputable def c93trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33000ccc033030cc33ce0fc3830ce0f3383fce
noncomputable def c93trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0003c0c0f00c3cc3f333cccc0f3333cccff3
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 15133544817
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3008ccec0cc03d00c0cf003043fd
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 21533544817
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc230080fd0ff4f0200f40c10f04cf000c00f03fc033d
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccff333c3ccfce3c38ccec0cf3f3
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 24093544817
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc23008f02030803d0cf4ff000c0cf003043fd
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fc3cf3f33f3b033cccc03f
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 25373544817
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300cfc3cce0c00830ce300cc0fc1000f403f0000c030f00030403fd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1059944837
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307cf000c303033c3c0c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008cfef3f8ffdc0f43fdcff7ffd
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1059944857
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c00c0cf0f3c0001
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbffd0ff73fd3ff4c02
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1059944877
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdff0403dcf070c10f04fc1f030cf0f3c00f000c3c30c3c00c1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf03333f8c3ef0fbcfec008ffdfff43fd33f7cfdcff4c02
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1059944897
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0ccc023ff7ffd33f80c100f7cf000c0cf0f0303fd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1059944937
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec0cc03d0ff4c023033c0c00c0cf000300c1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1059944957
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f8c023ff7ffdf00bc3d00f4c3df03003033c3cf003043fd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1059944977
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd030403d33f7cf000c3c3033c3c0c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c3e3ff7ffd300bc3e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1059945037
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c100f7cf000c3c3033c3c3c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c020ff4ffdfff7c3e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1059945057
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007c010307c3c00c0cf0f3c0001
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbffd0ff73fd3ff4c02
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1059945077
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f00bffd3008cfe0ff40c100f7cf000c0cf0f0f0ffd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1059945137
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0403dfff03fc3ff00c133f03f0f0f0cf000c3c30f3c3cfc
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfef0f8cfe3ffbffd30083fd33f7cfd3ff4c3e
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1059945157
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c100f7cf000c3c3033c3c3c
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c020ff4ffdfff7c3e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1059945177
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233f80c100c0cf0f0f003d
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1063144817
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f00bffd3008cfe0ff403df0f7cf000c0cf00304ffd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1066344817
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb033f0f8c02f008cfe3ff403d0ff7cf000c0cf00307ffd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 2349544817
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f307cf000c303033c00c1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfec0cfffd0ff73fd3ff4c02
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 3629544817
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c30400100c0cf0f3c3001
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfec0ccc02cff4ffdfff4cfe
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 6189544817
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f03ccfefff4c02f3f803d0ff7cf000c0cf00304ffd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 10029544817
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfec0cfc02fff4c0233f83fd30f7c3d030403033c3cf000f4ffd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 16429544817
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c30400100c0cf0f3c3001
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfec0ccc02cff4ffdfff4cfe
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 17709544817
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc3f33f8c02f00bcfe3ff403d0ff7cf000c0cf00307ffd
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 24109544817
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3008cfec0cc03d00c0cf003043fd
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 25389544817
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe0cff803fd03ff43002003040fc1000c030f003fc0003d
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff300cc0ff33c0fc03ff
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1075944837
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec0cc03d0ff4c0203303cc00c0cf000300c1
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1075944857
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fb0330ff4c0230f80c100f40cc00c0cf00f300fd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1075944877
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f300c10f043f000c00f033c00cc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333f83fe3ff8c3e0ff4c0200f80fe
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1075944957
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333f8ffe30080fd0ff4c3e0f0430103040cc00c0cf00f3003d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1075944977
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f40cc00c0cf00fc03cc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03303cccfe300830230f8ffe
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1075944997
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c100f04003d003300ccc000c030f0033c003cc
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3cfe300cc03330ccf83f3e00ff430020c0f830fe
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1075945037
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfe3ff7ffd33f7cfd0ff4c02
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1075945057
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3df0f4ffcfff00c133f3cfc00c0cf0f3c03fc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfefff4c02f3f43fd3ff7c02
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1075945077
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233f80c100c0cf00ff003d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1075945137
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333f8ffe30080fd0ff4c3e0f043fc03043f000c0cf003f003d
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1075945157
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffb03330f83fd3008cfe00f40c10f040fc00c0cf00ff00fd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1075945197
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffec0ccc3e0ff4c0233f803d03043c103f003033c03f00ff00fd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1079144817
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0233f803d00c0cf003043fd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 12602344817
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc20c0f83002033f403fd00f0803c1000f40cf0000c030f00030400fd
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c03cf00ccc0f330033c3cfe00ff830fe0fcf800fe033f8c033
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 25402344817
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fd0ff40c100c0cf00fc03c1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0cc3f303fc3fe30f80fe33f8ffe
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 4925544817
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fd0ff4c0203043c100c0cf00fc003d
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033cffe03f8cfe0ffb033
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 8765544817
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc20ff433d03f4c020304cf03fc033000c0c303cc003d
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc3cf033cccccfe30f8f3e3ffb3f3
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 11325544817
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fd0ff40c100c0cf00fc03c1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033f03330f8cfe3ff80f3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 12605544817
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00800fd033f403fd0030403c1000c030f0033c0003d
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0f330033c0ccf0f3f8c0330ccf83f3e0c3f80333
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21565544817
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0cc0ff33f8c0230f8ffe03f43c100f43f000c0cf003043fd
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 24125544817
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffec0cc3fd30080c100c0cf000f43c2
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 25405544817
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcffe30f8cfec0cc3fd00f40fd030403033c03f00f04c02
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 8861544817
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccc2303b03300f40fd00c0c300304c02
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 8893544817
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833d03f4c023cc00c100c0c300cc003d
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00fcc3c0cfc0cf3333f08c3e3cfb0f3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 12691944817
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc23008f02330803d00c0330030433d
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00fcc3cf33c0ccc33cccf0f3
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 21661544817
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc230080fd0ff4f0200f40c10f04cf000c00f03fc033d
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccff333c3ccfce3c38ccec0cf3f3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 21693544817
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403d03f40c100c0cf00fc03c1
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f03fcffe3308c3e33fb033
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 25491944817
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38f023308fc200f433d00c03300304c02
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff3f3cccf0f333ccff3
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
